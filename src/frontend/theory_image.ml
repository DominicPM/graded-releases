[@@@warning "+4"]

(** Trusted theory images; see the interface. *)
module L = Theory_loader
module J = Graded_wire.Json

(* The stores of a process hold one authority, claimed when the first store
   is created and not when this module loads, so that a program that links
   the library without opening a store, or claims the authority itself as a
   test of the codec does, is not shut out.  It lends it only to the image
   codec's reader for a sealed image's payload.  Whoever can seal an image
   with the user's secret decides what is admitted. *)
let authority =
  let lock = Mutex.create () and held = ref None in
  fun () -> Mutex.protect lock (fun () ->
      match !held with
      | Some authority -> authority
      | None ->
          let authority = Kernel.Image.claim () in
          held := Some authority;
          authority)

let file_format = 11
let magic = "GRADED-THEORY-IMAGE\n"
let suffix = ".gri"
let temporary_prefix = ".gri-write-"
let timings_suffix = ".grt"
let pointer_suffix = ".gpt"
let pointer_magic = "GRADED-PROOF-POINTER\n"
let digest_length = Digest.BLAKE256.hash_length
(* A proof pointer's length: its magic line, its key, the image key it
   names and its seal ({!section-pointers}). *)
let pointer_length = String.length pointer_magic + 3 * digest_length

type limits = { max_bytes : int; max_files : int; max_total_bytes : int; max_queued_bytes : int; max_encoders : int;
                max_encode_seconds : float }

let default_limits = {max_bytes = 1024 * 1024 * 1024; max_files = 262144;
                      max_total_bytes = 32 * 1024 * 1024 * 1024; max_queued_bytes = 256 * 1024 * 1024;
                      max_encoders = 4; max_encode_seconds = 600.}

type usage = {
  theories : int; declined : int; hits : int; misses : int; unusable : int;
  installed : int; install_failures : int; fallbacks : (string * int) list;
  from_image : int; partial : int; from_source : int;
  accepted : int; refused : int; missing : int;
  writes : int; write_failures : int; bytes_read : int; bytes_written : int;
  install_seconds : float; image_seconds : float; source_seconds : float; encoding : int; queued : int;
  queued_bytes : int; peak_queued_bytes : int; copied : int; packed : int; pointed : int;
}

let empty = {theories = 0; declined = 0; hits = 0; misses = 0; unusable = 0; installed = 0; install_failures = 0;
             fallbacks = []; from_image = 0; partial = 0; from_source = 0;
             accepted = 0; refused = 0; missing = 0; writes = 0; write_failures = 0; bytes_read = 0; bytes_written = 0;
             install_seconds = 0.; image_seconds = 0.; source_seconds = 0.; encoding = 0; queued = 0;
             queued_bytes = 0; peak_queued_bytes = 0; copied = 0; packed = 0; pointed = 0}

(* The key of each checked identity, computed once per process. An identity
   is held weakly: a key never keeps an old source generation alive. *)
module Keys = Ephemeron.K1.Make (struct
  type t = L.import_identity
  let equal = ( == )
  let hash identity = match L.identity_view identity with
    | L.Builtin_source _ -> 0
    | Checked_source {source; _} -> Source.identity source
end)

type location = Portable of string | Variant of {key : string; frontend : string}

(* Who vouches for an image's theorems: this user's own check, or a builder
   this machine trusted when it copied the image from a shared store. A
   signed image keeps its origin after its payload, under the seal. *)
type origin = Pack.origin = Built | Signed of { builder : string; public_key : string; fingerprint : string }
(* An image to write, with the proof pointer to its key that is written
   after it, if any ({!section-pointers}). *)
type job = { job_location : location; job_name : string; bytes : string; timings : string; job_pointer : string option }

(* A checked theory whose image awaits an encoder domain. *)
type deferred = { deferred_name : string; encode_deferred : unit -> job option }

(* What fetching a library's pack from a remote cache came to ({!section-remote}). *)
type remote_outcome =
  | Fetched of { identity : string; builder : string; fingerprint : string; bytes : int }
  | Held of string
  | Absent
  | Unreachable of string
  | Refused of string

type remote_fetch = { cache : string; remote_library : string; outcome : remote_outcome }

type t = {
  directory : string;
  secret : string;
  frontend : string;
  limits : limits;
  read : bool;
  housekeeping : bool;
  lock : Mutex.t;
  mutable root : Unix.stats;
  mutable counts : usage;
  mutable recent : (string * string) list;
  keys : string option Keys.t;
  refused_variants : (location, Unix.stats) Hashtbl.t;
  jobs : job Queue.t;
  wake : Condition.t;
  mutable worker : unit Domain.t option;
  deferred : deferred Queue.t;
  mutable encoder_domains : unit Domain.t list;
  mutable stopping : bool;
  mutable encoders : int;
  mutable deferring : int;
  mutable writing : bool;
  mutable queued_bytes : int;
  mutable since_housekeeping : int;
  housekeeping_lock : Mutex.t;
  headers : (string, string option) Hashtbl.t;
  seconds : (string, float) Hashtbl.t;  (* By theory: how long its latest check took. *)
  recorded : (string, unit) Hashtbl.t;  (* The theories this store recorded since it was opened. *)
  mutable seconds_changed : bool;  (* Whether [seconds] changed since it was last written. *)
  mutable seconds_written : float;  (* When [seconds] was last written. *)
  trust : Builder_signature.trust;  (* The builders whose signed images this store admits. *)
  shared : shared list;  (* The shared stores it copies signed images from. *)
  compare : bool;  (* Whether it compares signed images with fresh checks ([--verify-images]). *)
  sessions : (string, session) Hashtbl.t;  (* By key: each session this store opened. *)
  interfaces : (string, string option) Hashtbl.t;
  (* By key: the interface digest the loader took of the theory checked or
     installed at that key, as its importers' sessions name it. *)
  measured_interfaces : (string, string option) Hashtbl.t;
  (* By image key, the interface digest a measuring session took of each
     theory it checked or installed, for the library's interface a pack
     records: never offered to a load, which offers [interfaces] only. *)
  interfaced : unit Keys.t;  (* The import identities whose interface digest [interfaces] has. *)
  exact : (string, bool) Hashtbl.t;
  (* By key: whether the image installed at that key by a measuring session
     ({!verifier}'s [exactness]) reads alike over its export view, which a
     pack records of its member. *)
  packs : packs;  (* The packs it reads. *)
  trusted : (string * string * string, int) Hashtbl.t;  (* By builder, key and fingerprint: theories trusted. *)
  mutable comparisons : comparison list;  (* What comparing signed images found, newest first. *)
  mutable fetches : remote_fetch list;  (* What each fetch from a remote cache came to, newest first. *)
}

(* A shared store: a directory of published images and the signed indexes
   that vouch for them, read by digest ({!section-shared}). *)
and shared = {
  shared_directory : string;
  shared_lock : Mutex.t;
  seen : (string, unit) Hashtbl.t;  (* The index files read, admitted or not. *)
  entries : (string, entry list) Hashtbl.t;  (* By image file: what verified indexes say of it. *)
  mutable scanned : float;  (* When the indexes were last listed. *)
}

(* What a verified index says of one image: its payload's digest and
   theory, and who signed the index. *)
and entry = { digest : string; theory : string; index_signer : Builder_signature.verified }

(* A session: its theory, the theories it imports and the digest of its source. *)
and session = { session_theory : string; session_imports : string list; session_source : string }

and comparison = { compared_theory : string; compared_origin : origin; difference : string option }

(* The packs a store reads ({!section-packs}): the latest of each library
   that this front end recorded, as the last scan of their directory found
   them. *)
and packs = {
  pack_lock : Mutex.t;
  mutable pack_scanned : float;  (* When the directory was last looked at. *)
  mutable listing : (float * int) option;  (* Its modification time and inode then. *)
  mutable readable : Pack.t list;
  read_packs : (string, (float * int * int) * Pack.t option) Hashtbl.t;
  (* By index file: its time, inode and size when read, and the pack if it was usable. *)
  rejected : (string * int, unit) Hashtbl.t;  (* Members refused, by pack identity and rank. *)
  uses : (string, Pack.t * int) Hashtbl.t;  (* By identity: each pack members were read from, and how many. *)
  shared_listings : (string, float * int) Hashtbl.t;
  (* By shared store: the modification time and inode of its packs directory when last listed. *)
  shared_refused : (string, unit) Hashtbl.t;  (* Published packs refused in this process, by identity. *)
  mutable copying : bool;  (* Whether a domain is copying published packs, outside [pack_lock]. *)
  mutable copied : bool;  (* Whether a copy of published packs has ended in this process. *)
  copy_ended : Condition.t;  (* Signalled, under [pack_lock], when a copy ends. *)
}

let change store update = Mutex.protect store.lock (fun () -> store.counts <- update store.counts)

let refuse store theory reason =
  Mutex.protect store.lock (fun () ->
      store.recent <- (theory, reason) :: List.filteri (fun index _ -> index < 15) store.recent)

(* {2 The owned store} *)

let owned stat = stat.Unix.st_uid = Unix.getuid () && stat.st_perm land 0o022 = 0
let same_inode left right = left.Unix.st_dev = right.Unix.st_dev && left.st_ino = right.st_ino

let make_root directory =
  (match Unix.lstat directory with
   | _ -> ()
   | exception Unix.Unix_error (Unix.ENOENT, _, _) ->
       Graded_core.File.make_directory (Filename.dirname directory);
       (try Unix.mkdir directory 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ()));
  let stat = Unix.lstat directory in
  if stat.st_kind <> Unix.S_DIR || not (owned stat) then
    invalid_arg "theory image store must be a real owned directory, not writable by other users";
  stat

(* A store whose directory was removed, as by cleaning [_build], recreates
   it; any other replacement is refused. *)
let root store =
  match Unix.lstat store.directory with
  | current when current.st_kind = Unix.S_DIR && owned current && same_inode current store.root -> ()
  | _ -> Refusal.refuse "theory image store changed identity or ownership"
  | exception Unix.Unix_error (Unix.ENOENT, _, _) -> store.root <- make_root store.directory

let filename = function
  | Portable key -> Digest.BLAKE256.to_hex key ^ suffix
  | Variant {key; frontend} -> Digest.BLAKE256.to_hex key ^ "." ^ Digest.BLAKE256.to_hex frontend ^ suffix

let path store location = Filename.concat store.directory (filename location)

(* The file beside an image that keeps how long its proofs took. *)
let timings_filename image = Filename.chop_suffix image suffix ^ timings_suffix
let timings_path store location = Filename.concat store.directory (timings_filename (filename location))

let primary_filename name =
  let hex_length = 2 * digest_length in
  if String.length name = 2 * hex_length + 1 + String.length suffix && name.[hex_length] = '.'
  then Some (String.sub name 0 hex_length ^ suffix)
  else None

let regular stat = stat.Unix.st_kind = Unix.S_REG && stat.st_uid = Unix.getuid () && stat.st_nlink = 1
                   && stat.st_perm land 0o077 = 0

let with_descriptor path flags mode action =
  let descriptor = Unix.openfile path flags mode in
  match action descriptor with
  | value -> Unix.close descriptor; value
  | exception exn -> Unix.close descriptor; raise exn

let same_record left right =
  same_inode left right && left.Unix.st_size = right.Unix.st_size
  && left.Unix.st_mtime = right.Unix.st_mtime && left.Unix.st_ctime = right.Unix.st_ctime

let already_refused store location stat =
  match location with
  | Portable _ -> false
  | Variant _ ->
      Mutex.protect store.lock (fun () ->
          match Hashtbl.find_opt store.refused_variants location with
          | Some previous when same_record previous stat -> true
          | Some _ -> Hashtbl.remove store.refused_variants location; false
          | None -> false)

let remember_refusal store location stat =
  match location with
  | Portable _ -> ()
  | Variant _ ->
      Mutex.protect store.lock (fun () ->
          if Hashtbl.length store.refused_variants >= store.limits.max_files then Hashtbl.clear store.refused_variants;
          Hashtbl.replace store.refused_variants location stat)

(* An image as read: its bytes follow [secret_length] bytes of room, into
   which {!decode} puts the secret to check the seal without copying the
   image. *)
type image_bytes = Missing | Previously_refused | Read of bytes * Unix.stats

let secret_length = 32

(* Files a store has opened to read loose images and their timings, for
   the contract that a pack member is read without opening one. *)
let loose_opens = Atomic.make 0

let read_bytes store location =
  root store;
  let path = path store location in
  match Unix.lstat path with
  | exception Unix.Unix_error (Unix.ENOENT, _, _) -> Missing
  | stat ->
      if not (regular stat) then Refusal.refuse "the image is not a private regular file of this user";
      if stat.st_size > store.limits.max_bytes then Refusal.refuse "the image exceeds its size bound";
      if already_refused store location stat then Previously_refused
      else with_descriptor path [Unix.O_RDONLY; O_CLOEXEC] 0 (fun descriptor ->
          Atomic.incr loose_opens;
          let opened = Unix.fstat descriptor in
          if not (same_inode opened stat) || not (regular opened) || opened.st_size <> stat.st_size then
            Refusal.refuse "the image changed while it was opened";
          let bytes = Bytes.create (secret_length + opened.st_size) in
          let rec fill offset =
            if offset < Bytes.length bytes then
              match Unix.read descriptor bytes offset (Bytes.length bytes - offset) with
              | 0 -> Refusal.refuse "the image ended early"
              | count -> fill (offset + count) in
          fill secret_length;
          Read (bytes, opened))

(* Eviction goes by last use, which a read that was used records as the
   image's time, at most once a minute, so that a warm load costs at most
   one call an image. A variant is evicted no later than its portable
   counterpart, so that is touched with it. *)
let touch store location (stat : Unix.stats) =
  if Unix.gettimeofday () -. stat.st_mtime > 60. then begin
    let touched location = try Unix.utimes (path store location) 0. 0. with Unix.Unix_error _ -> () in
    touched location;
    match location with
    | Variant {key; _} -> touched (Portable key)
    | Portable _ -> ()
  end

(* The theory an image names in its header, which only orders eviction:
   nothing is admitted on its word, before the seal is checked. [None] for
   a file this build cannot read, such as one of another format. *)
let header_name path =
  match with_descriptor path [Unix.O_RDONLY; O_CLOEXEC] 0 (fun descriptor ->
      let head = Bytes.create 4096 in
      Bytes.sub_string head 0 (Unix.read descriptor head 0 (Bytes.length head))) with
  | exception Unix.Unix_error _ -> None
  | head ->
      let length = String.length head and position = ref (String.length magic) in
      let int () = Image_codec.integer head position in
      match
        if length < !position || not (String.equal (String.sub head 0 !position) magic) || int () <> file_format then None
        else (
          position := !position + digest_length;
          let size = int () in
          if size > length - !position then None else Some (String.sub head !position size))
      with
      | name -> name
      | exception Image_codec.Malformed _ -> None

(* The front end a file's name gives it, if it is a variant, so that each
   theory's portable images and each front end's variants of it are kept
   apart. *)
let frontend_of_filename name =
  match primary_filename name with
  | Some _ -> String.sub name (2 * digest_length + 1) (String.length name - 2 * digest_length - 1 - String.length suffix)
  | None -> ""

(* Keep the latest pack of each library ({!section-packs}), of those built
   here and of those copied, and the one before it for an hour after the
   latest was written, so that a process
   reading it meanwhile can finish; remove every other index, segments no
   kept index names that are over an hour old, as a pack being written
   writes its segments first, and the temporaries of writes interrupted
   over an hour ago. Returns the files and bytes kept, which count against
   the store's allowances. An index is read here without its seal, to
   order housekeeping only. *)
let pack_housekeeping store =
  let directory = Filename.concat store.directory "packs" in
  match Sys.readdir directory with
  | exception Sys_error _ -> 0, 0
  | names ->
      let now = Unix.gettimeofday () and hour = 3600. in
      let unlink path = try Unix.unlink path with Unix.Unix_error _ -> () in
      let indexes = ref [] and segments = ref [] in
      Array.iter (fun name ->
          let path = Filename.concat directory name in
          match Unix.lstat path with
          | stat when stat.st_kind = Unix.S_REG ->
              if String.starts_with ~prefix:"." name then (if now -. stat.st_mtime > hour then unlink path)
              else if Filename.check_suffix name Pack.suffix then indexes := (path, stat) :: !indexes
              else if Filename.check_suffix name Pack.segment_suffix then segments := (name, path, stat) :: !segments
          | _ -> ()
          | exception Unix.Unix_error _ -> ()) names;
      let libraries = Hashtbl.create 8 in
      List.iter (fun (path, (stat : Unix.stats)) ->
          match Pack.summary ~max_bytes:store.limits.max_bytes path with
          | None -> if now -. stat.st_mtime > hour then unlink path
          | Some summary ->
              let library = summary.summary_library, summary.summary_copied in
              let known = Option.value ~default:[] (Hashtbl.find_opt libraries library) in
              Hashtbl.replace libraries library ((stat.st_mtime, path, stat.st_size, summary.summary_segments) :: known))
        !indexes;
      let kept = ref [] in
      Hashtbl.iter (fun _ packs ->
          match List.sort (fun left right -> compare right left) packs with
          | [] -> ()
          | ((latest, _, _, _) as newest) :: older ->
              kept := newest :: !kept;
              List.iteri (fun index ((_, path, _, _) as pack) ->
                  if index = 0 && now -. latest < hour then kept := pack :: !kept else unlink path) older) libraries;
      let referenced = Hashtbl.create 64 in
      List.iter (fun (_, _, _, segments) -> List.iter (fun segment -> Hashtbl.replace referenced segment ()) segments) !kept;
      let files = ref (List.length !kept) and bytes = ref (List.fold_left (fun total (_, _, size, _) -> total + size) 0 !kept) in
      List.iter (fun (name, path, (stat : Unix.stats)) ->
          if Hashtbl.mem referenced name || now -. stat.st_mtime <= hour then (incr files; bytes := !bytes + stat.st_size)
          else unlink path) !segments;
      !files, !bytes

(* Keep the store within its allowances, and remove this writer's
   temporaries an interrupted write left. Beyond an allowance, it evicts to
   a tenth below it, so that it does not read the store again after a few
   more writes: first files this build cannot read, then images of a theory
   that a later one of the same theory and slot has superseded, then the
   rest, each the least recently used first. *)
let housekeeping store =
  if Mutex.try_lock store.housekeeping_lock then
  Fun.protect ~finally:(fun () -> Mutex.unlock store.housekeeping_lock) @@ fun () ->
  let entries = Hashtbl.create 1024 and stale = ref [] and stale_staging = ref [] and timings = ref [] and pointers = ref [] in
  let directory = Unix.opendir store.directory in
  Fun.protect ~finally:(fun () -> Unix.closedir directory) (fun () ->
      try while true do
          let name = Unix.readdir directory in
          let path = Filename.concat store.directory name in
          if Filename.check_suffix name suffix then
            match Unix.lstat path with
            | stat when regular stat -> Hashtbl.replace entries name (stat.st_mtime, stat.st_size, path)
            | _ -> ()
            | exception Unix.Unix_error _ -> ()
          else if String.starts_with ~prefix:temporary_prefix name then
            match Unix.lstat path with
            | stat when regular stat && Unix.gettimeofday () -. stat.st_mtime > 3600. -> stale := path :: !stale
            | stat when stat.st_kind = Unix.S_DIR && owned stat && Unix.gettimeofday () -. stat.st_mtime > 3600. ->
                stale_staging := path :: !stale_staging
            | _ -> ()
            | exception Unix.Unix_error _ -> ()
          else if Filename.check_suffix name timings_suffix then
            match Unix.lstat path with
            | stat when regular stat && Unix.gettimeofday () -. stat.st_mtime > 3600. -> timings := (name, path) :: !timings
            | _ -> ()
            | exception Unix.Unix_error _ -> ()
          else if Filename.check_suffix name pointer_suffix then
            match Unix.lstat path with
            | stat when stat.st_kind = Unix.S_REG && Unix.gettimeofday () -. stat.st_mtime > 3600. -> pointers := path :: !pointers
            | _ -> ()
            | exception Unix.Unix_error _ -> ()
        done with End_of_file -> ());
  List.iter (fun path -> try Unix.unlink path with Unix.Unix_error _ -> ()) !stale;
  List.iter Graded_core.File.remove_tree !stale_staging;
  (* Timings are written before their image, so only those an hour old
     whose image is gone are orphans. *)
  List.iter (fun (name, path) ->
      if not (Hashtbl.mem entries (Filename.chop_suffix name timings_suffix ^ suffix)) then
        try Unix.unlink path with Unix.Unix_error _ -> ()) !timings;
  (* Pointers are written after their image, so only those an hour old that
     name no image left, portable or variant, are removed, and any that
     cannot be read; the seal is not checked, since this only deletes. *)
  if !pointers <> [] then begin
    let keys = Hashtbl.create (Hashtbl.length entries) in
    Hashtbl.iter (fun name _ -> Hashtbl.replace keys (String.sub name 0 (min (String.length name) (2 * digest_length))) ()) entries;
    List.iter (fun path ->
        let target = match In_channel.with_open_bin path In_channel.input_all with
          | text when String.length text = pointer_length ->
              Some (Digest.BLAKE256.to_hex (String.sub text (String.length pointer_magic + digest_length) digest_length))
          | _ -> None
          | exception Sys_error _ -> None in
        if not (Option.fold ~none:false ~some:(Hashtbl.mem keys) target) then
          try Unix.unlink path with Unix.Unix_error _ -> ()) !pointers
  end;
  (* Packs count against the allowances, but only loose images are evicted
     to keep within them. *)
  let pack_files, pack_bytes = pack_housekeeping store in
  let count = ref (Hashtbl.length entries + pack_files)
  and bytes = ref (Hashtbl.fold (fun _ (_, size, _) sum -> sum + size) entries pack_bytes) in
  if !count > store.limits.max_files || !bytes > store.limits.max_total_bytes then begin
    let names = Hashtbl.fold (fun name (_, _, path) names ->
        let theory = match Hashtbl.find_opt store.headers name with
          | Some theory -> theory
          | None -> let theory = header_name path in Hashtbl.replace store.headers name theory; theory in
        (name, theory) :: names) entries [] in
    Hashtbl.filter_map_inplace (fun name theory -> if Hashtbl.mem entries name then Some theory else None) store.headers;
    (* The latest use of each theory in each slot. *)
    let latest = Hashtbl.create 1024 in
    List.iter (fun (name, theory) -> Option.iter (fun theory ->
        let time, _, _ = Hashtbl.find entries name and slot = theory, frontend_of_filename name in
        match Hashtbl.find_opt latest slot with
        | Some known when known >= time -> ()
        | Some _ | None -> Hashtbl.replace latest slot time) theory) names;
    (* A variant must leave before its portable counterpart, which every
       frontend can read. Use the earlier of their times so a recent variant
       still has a chance to survive an older, unrelated portable record. *)
    let ordered = List.map (fun (name, theory) ->
        let time, size, path = Hashtbl.find entries name in
        let standing = match theory with
          | None -> 0
          | Some theory -> if Hashtbl.find latest (theory, frontend_of_filename name) > time then 1 else 2 in
        let portable = Option.bind (primary_filename name) (Hashtbl.find_opt entries) in
        let time, independent = match portable with
          | Some (primary_time, _, _) -> min time primary_time, false
          | None -> time, true in
        (standing, time, independent, size, path)) names |> List.sort compare in
    let below limit = limit - limit / 10 in
    let files = below store.limits.max_files and total = below store.limits.max_total_bytes in
    List.iter (fun (_, _, _, size, path) ->
        if !count > files || !bytes > total then (
          (try Unix.unlink path with Unix.Unix_error _ -> ());
          (try Unix.unlink (timings_filename path) with Unix.Unix_error _ -> ());
          decr count; bytes := !bytes - size)) ordered
  end

(* {2 The secret that seals a user's images} *)

let secret_path () =
  let absolute name = match Sys.getenv_opt name with
    | Some path when not (Filename.is_relative path) -> Some path
    | _ -> None in
  let state = match absolute "XDG_STATE_HOME", absolute "HOME" with
    | Some state, _ -> state
    | None, Some home -> List.fold_left Filename.concat home [".local"; "state"]
    | None, None -> Refusal.refuse "neither XDG_STATE_HOME nor HOME names a place for the theory image secret" in
  List.fold_left Filename.concat state ["graded"; "theory-image-secret"]

(* Hard links are no concern here, and creation holds a second one briefly. *)
let read_secret path =
  let stat = Unix.lstat path in
  if stat.st_kind <> Unix.S_REG || stat.st_uid <> Unix.getuid () || stat.st_perm land 0o077 <> 0
     || stat.st_size <> secret_length then
    Refusal.refuse (path ^ " is not a private secret of this user");
  In_channel.with_open_bin path (fun channel -> really_input_string channel secret_length)

(* Linked into place only once complete, so a racing process reads the winner's. *)
let create_secret path =
  Graded_core.File.make_directory (Filename.dirname path);
  let random = In_channel.with_open_bin "/dev/urandom" (fun channel -> really_input_string channel secret_length) in
  let temporary = Printf.sprintf "%s.%d-%d" path (Unix.getpid ()) (Domain.self () :> int) in
  with_descriptor temporary [Unix.O_WRONLY; O_CREAT; O_EXCL; O_CLOEXEC] 0o600 (fun descriptor ->
      ignore (Unix.write_substring descriptor random 0 secret_length));
  Fun.protect ~finally:(fun () -> try Unix.unlink temporary with Unix.Unix_error _ -> ()) (fun () ->
      try Unix.link temporary path with Unix.Unix_error (Unix.EEXIST, _, _) -> ())

let user_secret () =
  let path = secret_path () in
  match read_secret path with
  | secret -> secret
  | exception Unix.Unix_error (Unix.ENOENT, _, _) -> create_secret path; read_secret path

let write_file store target bytes =
  root store;
  let temporary = Filename.concat store.directory
      (Printf.sprintf "%s%d-%d-%s" temporary_prefix (Unix.getpid ()) (Domain.self () :> int)
         (Digest.BLAKE256.to_hex (Digest.BLAKE256.string (Filename.basename target ^ string_of_float (Unix.gettimeofday ()))))) in
  match with_descriptor temporary [Unix.O_WRONLY; O_CREAT; O_EXCL; O_CLOEXEC] 0o600 (fun descriptor ->
      let rec drain offset =
        if offset < String.length bytes then
          drain (offset + Unix.write_substring descriptor bytes offset (String.length bytes - offset)) in
      drain 0; Unix.rename temporary target) with
  | () -> ()
  | exception error -> (try Unix.unlink temporary with Unix.Unix_error _ -> ()); raise error

(* {2 How long the proofs took}

   The time each proof took varies from one check to the next, so it is not
   in the image, whose bytes depend only on what was checked: it is kept in
   a text file beside the image, named after it with {!timings_suffix}. Its
   first line is the milliseconds of all the image's proofs, and each
   further line an obligation's command offset, ordinal and milliseconds.
   It is unsealed and only orders regression runs and reports: one that is
   missing, too large, not this user's or malformed counts as no time. A
   theory whose obligations' lines would take it beyond [timings_bytes]
   keeps only the total, so that no timings file written is larger. *)
let timings_bytes = 1024 * 1024

let milliseconds seconds = int_of_float (Float.round (Float.max 0. seconds *. 1000.))

let encode_timings obligations =
  let total = List.fold_left (fun total (_, _, milliseconds) -> total + milliseconds) 0 obligations in
  let whole = String.concat "" ((string_of_int total ^ "\n")
                                :: List.map (fun (offset, ordinal, milliseconds) ->
                                    Printf.sprintf "%d %d %d\n" offset ordinal milliseconds) obligations) in
  if String.length whole <= timings_bytes then whole else string_of_int total ^ "\n"

(* The text of an image's timings, or none if it is missing, too large or
   not this user's. *)
let timings_text path =
  match Unix.lstat path with
  | stat when regular stat && stat.st_size <= timings_bytes ->
      Atomic.incr loose_opens; In_channel.with_open_bin path In_channel.input_all
  | _ -> ""
  | exception (Unix.Unix_error _ | Sys_error _) -> ""

(* The total and each obligation's milliseconds, by command offset and ordinal. *)
let parse_timings text =
  let table = Hashtbl.create 16 in
  let total =
    match String.split_on_char '\n' text with
    | first :: lines ->
        List.iter (fun line -> match List.map int_of_string_opt (String.split_on_char ' ' line) with
            | [Some offset; Some ordinal; Some milliseconds] when milliseconds >= 0 ->
                Hashtbl.replace table (offset, ordinal) milliseconds
            | _ -> ()) lines;
        Option.value ~default:0 (Option.bind (int_of_string_opt first) (fun total -> if total >= 0 then Some total else None))
    | [] -> 0 in
  total, table

let read_timings path = parse_timings (timings_text path)

(* An image's timings are written first, so that an image never lacks the
   timings written with it, and removed if the image cannot be written;
   timings that cannot be written leave the image without them, which is no
   failure of the image. *)
let write_bytes store location ~timings bytes =
  let timings_path = timings_path store location in
  (try write_file store timings_path timings
   with Unix.Unix_error _ | Sys_error _ -> ());
  try write_file store (path store location) bytes
  with error -> (try Unix.unlink timings_path with Unix.Unix_error _ -> ()); raise error

(* {2 The file format}

   The magic line and file format, the key, the theory's name, what its
   proofs used (the methods they called and the engines those entered,
   sorted, for {!proof_usages} to read from the head of the file), the
   obligations as (command offset, ordinal, theorem, occurrences, methods)
   tuples, the kernel image of their theorems, then either the whole theory ({!Theory.write_image}
   in {!Image_codec}'s encoding) with the identity of the front end that
   wrote it, or why it could not be recorded, and the BLAKE2b-256 digest of
   everything before it.  A theory recorded whole keeps its obligations too,
   for the readers that check its commands with their proofs from the image
   instead of installing it, as every reader under another front end must.
   Such a reader runs no proof, so each obligation also keeps what its proof
   reported of the names it reads, the occurrences a page links, as
   {!Image_codec} bytes of their own, readable in the signature of the
   lexical theory of the obligation. Nothing in it depends on when or how
   fast the theory was checked, so that two checks of the same sources
   write the same bytes; how long the proofs took is kept beside it. *)

(* What an obligation stores: its theorem's place in the kernel image, its
   proof's occurrences, as {!Image_codec.contents} wrote them, and the
   methods it called and engines they entered. *)
type stored = { index : int; occurrences : string; methods : string list }

type whole = Whole of { frontend : string; contents : string } | Fallback of string

let add_int buffer n =
  let rec go n =
    if n < 0x80 then Buffer.add_char buffer (Char.unsafe_chr n)
    else (Buffer.add_char buffer (Char.unsafe_chr (n land 0x7f lor 0x80)); go (n lsr 7)) in
  if n < 0 then invalid_arg "theory image: negative integer" else go n

let add_string buffer text = add_int buffer (String.length text); Buffer.add_string buffer text

(* BLAKE2 is not open to length extension, so prefixing a fixed-length secret
   is a sound keyed digest. The seal is computed over [secret_length] bytes
   of room before the body, filled with the secret, so that the image is
   not copied to prefix it. *)
let seal_in secret room ~stop =
  Bytes.blit_string secret 0 room 0 secret_length;
  let seal = Digest.BLAKE256.subbytes room 0 stop in
  Bytes.fill room 0 secret_length '\000';
  seal

let add_strings buffer texts = add_int buffer (List.length texts); List.iter (add_string buffer) texts

(* The payload: everything a builder signs of an image, and everything of
   an image this user built but its seal. *)
let payload ~key ~name obligations kernel whole =
  let buffer = Buffer.create (String.length kernel + 1024) in
  Buffer.add_string buffer magic;
  add_int buffer file_format;
  Buffer.add_string buffer key;
  add_string buffer name;
  add_strings buffer (List.sort_uniq String.compare (List.concat_map (fun (_, _, _, methods) -> methods) obligations));
  add_int buffer (List.length obligations);
  List.iteri (fun index (offset, ordinal, occurrences, methods) ->
      add_int buffer offset; add_int buffer ordinal; add_int buffer index; add_string buffer occurrences;
      add_strings buffer methods) obligations;
  add_string buffer kernel;
  (match whole with
   | Whole {frontend; contents} -> add_int buffer 1; add_string buffer frontend; add_string buffer contents
   | Fallback reason -> add_int buffer 0; add_string buffer reason);
  buffer

(* An image as this user's store keeps it: the payload, written into
   [buffer], a signed image's origin, and the seal over both. *)
let seal_image ~secret ~origin buffer =
  let trailer = match origin with
    | Built -> ""
    | Signed {builder; public_key; fingerprint} ->
        let trailer = Buffer.create 256 in
        add_int trailer 1; add_string trailer builder; add_string trailer public_key; add_string trailer fingerprint;
        Buffer.contents trailer in
  let length = Buffer.length buffer + String.length trailer in
  let sealed = Bytes.create (secret_length + length + digest_length) in
  Buffer.blit buffer 0 sealed secret_length (Buffer.length buffer);
  Bytes.blit_string trailer 0 sealed (secret_length + Buffer.length buffer) (String.length trailer);
  Bytes.blit_string (seal_in secret sealed ~stop:(secret_length + length)) 0 sealed (secret_length + length) digest_length;
  Bytes.sub_string sealed secret_length (length + digest_length)

(* The fields of a payload in [body] from [start], up to [stop] at most:
   its obligations, the bytes of its kernel image, undecoded, its record,
   and where it ends. No seal or signature is checked here. *)
let read_payload ~key ~name body ~start ~stop =
  let length = stop in
  let position = ref start in
  let fail what = Refusal.refuse ("the image has a malformed " ^ what) in
  let int () = Image_codec.integer body position in
  let raw count =
    if count > length - !position then fail "field";
    let text = String.sub body !position count in
    position := !position + count; text in
  if not (String.equal (raw (String.length magic)) magic) then fail "header";
  if int () <> file_format then Refusal.refuse "the image has an unsupported format";
  if not (String.equal (raw digest_length) key) then Refusal.refuse "the image belongs to another key";
  if not (String.equal (raw (int ())) name) then Refusal.refuse "the image belongs to another theory";
  let strings () =
    let count = int () in
    if count > length then fail "method count";
    List.init count (fun _ -> raw (int ())) in
  ignore (strings ());
  let count = int () in
  if count > length then fail "obligation count";
  let table = Hashtbl.create (max 16 count) in
  for _ = 1 to count do
    let offset = int () in
    let ordinal = int () in
    let index = int () in
    let occurrences = raw (int ()) in
    let methods = strings () in
    Hashtbl.replace table (offset, ordinal) {index; occurrences; methods}
  done;
  let kernel = raw (int ()) in
  let whole = match int () with
    | 0 -> Fallback (raw (int ()))
    | 1 -> let frontend = raw (int ()) in Whole {frontend; contents = raw (int ())}
    | _ -> fail "theory record" in
  table, kernel, whole, !position

(* A signed image's origin, between its payload and its seal. *)
let read_origin body ~start ~stop =
  if start = stop then Built
  else
    let position = ref start in
    let fail what = Refusal.refuse ("the image has a malformed " ^ what) in
    let raw () =
      let count = Image_codec.integer body position in
      if count > stop - !position then fail "origin";
      let text = String.sub body !position count in
      position := !position + count; text in
    match Image_codec.integer body position with
    | 1 ->
        let builder = raw () in
        let public_key = raw () in
        let fingerprint = raw () in
        if !position <> stop then fail "trailer";
        Signed {builder; public_key; fingerprint}
    | _ -> fail "origin"

(* An image read for loading: its obligations, the kernel image of their
   theorems, its record and who vouches for it. *)
type decoded = { table : (int * int, stored) Hashtbl.t; kernel : Kernel.Image.t; whole : whole; origin : origin }

let decoded table kernel whole origin =
  let kernel = Kernel.Image.decode kernel in
  Hashtbl.iter (fun _ {index; _} ->
      if index >= Kernel.Image.size kernel then Refusal.refuse "the image has a malformed theorem reference") table;
  {table; kernel; whole; origin}

(* Check an image's seal and read its fields: [bytes] holds the image after
   [secret_length] bytes of room, as {!read_bytes} returns it, and is not
   changed after its seal is checked. Also where its payload ends. *)
let unseal ~secret ~key ~name bytes =
  let total = Bytes.length bytes in
  if total < secret_length + digest_length then Refusal.refuse "the image is truncated";
  let length = total - digest_length in
  let seal = seal_in secret bytes ~stop:length in
  let body = Bytes.unsafe_to_string bytes in
  if not (String.equal seal (String.sub body length digest_length)) then
    Refusal.refuse "the image's seal does not match its contents and this user's secret";
  let table, kernel, whole, stop = read_payload ~key ~name body ~start:secret_length ~stop:length in
  table, kernel, whole, read_origin body ~start:stop ~stop:length, stop

let decode ~secret ~key ~name bytes =
  let table, kernel, whole, origin, _ = unseal ~secret ~key ~name bytes in
  decoded table kernel whole origin

(* {2:shared Shared stores}

   A shared store is a directory into which builders publish images and
   from which other machines copy them: for now on a local or network file
   system, though nothing in it depends on one, so that an HTTP cache can
   serve the same files. It holds the marker file [graded-shared-images];
   each published image, its payload alone, under the file name a local
   store gives it; and in [indexes] the signed index of each publication,
   named by the BLAKE2b-256 digest of its text, so that every file is
   immutable once its name is known. An index's text is [graded-image-index
   1], a line [prover] with the identity of the kernel that checked its
   images ({!Trusted_identity.digest}), and a line [image] for each image
   with its file name, the digest of its payload and its theory, followed by
   an OpenSSH signature over the text before it ({!Builder_signature}).

   A reader verifies each index once a process, when an image it lacks is
   first looked for, spawning one [ssh-keygen] an index and none an image.
   An image is then admitted only when the digest of its payload is one that
   a verified index, of this prover, gives its file name and theory, and its
   payload names the key and theory being loaded: what was signed is exactly
   what is read. The reader copies it into its own store sealed with this
   user's secret and naming the builder, and reads that copy afterwards,
   asking each time whether the builder's key is still trusted. *)

let shared_marker = "graded-shared-images"
let shared_format = "graded-shared-image-store 1\n"
let index_directory = "indexes"
let index_suffix = ".index"
let index_header = "graded-image-index 1"
let armour = "-----BEGIN SSH SIGNATURE-----"
let largest_index = 256 * 1024 * 1024

(* How often a reader lists a shared store's indexes again, for the images
   a builder has published since. *)
let rescan_interval = 30.

let absolute path = if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path

let open_shared directory =
  let directory = absolute directory in
  match In_channel.with_open_bin (Filename.concat directory shared_marker) In_channel.input_all with
  | text when String.equal text shared_format ->
      {shared_directory = directory; shared_lock = Mutex.create (); seen = Hashtbl.create 16; entries = Hashtbl.create 1024;
       scanned = neg_infinity}
  | _ -> Refusal.refuse (directory ^ " is a shared image store of another format")
  | exception Sys_error _ -> Refusal.refuse (directory ^ " is not a shared image store: it has no " ^ shared_marker ^ " file")

(* A file of a shared store, if present: a regular file within [limit].
   Others may own it; what it holds is vouched for by a signature, not by
   its owner. *)
let read_shared path limit =
  match Unix.lstat path with
  | exception Unix.Unix_error (Unix.ENOENT, _, _) -> None
  | stat ->
      if stat.st_kind <> Unix.S_REG then Refusal.refuse (path ^ " is not a regular file");
      if stat.st_size > limit then Refusal.refuse (path ^ " exceeds its size bound");
      Some (In_channel.with_open_bin path In_channel.input_all)

(* A file name an index may give: one a local store would, so that no name
   reaches outside the store. *)
let image_name name =
  let hex text = String.for_all (function '0' .. '9' | 'a' .. 'f' -> true | _ -> false) text
                 && String.length text = 2 * digest_length in
  Filename.check_suffix name suffix
  && match String.split_on_char '.' (Filename.chop_suffix name suffix) with
  | [key] -> hex key
  | [key; frontend] -> hex key && hex frontend
  | _ -> false

(* Where the signature starts: the last armour line of the text. *)
let signature_start text =
  let matches index =
    let rec from offset = offset = String.length armour
                          || (text.[index + offset] = armour.[offset] && from (offset + 1)) in
    from 0 in
  let rec find index = if index < 0 then None else if matches index then Some index else find (index - 1) in
  find (String.length text - String.length armour)

(* An index's signed text, its signature, its prover and its images. *)
let parse_index text =
  match signature_start text with
  | None -> Error "it has no signature"
  | Some at ->
      let message = String.sub text 0 at and signature = String.sub text at (String.length text - at) in
      let image line = match String.split_on_char ' ' line with
        | ["image"; file; digest; theory] when image_name file ->
            (match Digest.BLAKE256.of_hex digest with
             | digest -> Some (file, digest, theory)
             | exception Invalid_argument _ -> None)
        | _ -> None in
      match String.split_on_char '\n' message with
      | header :: prover :: lines when String.equal header index_header ->
          (match String.split_on_char ' ' prover, List.rev lines with
           | ["prover"; prover], "" :: lines ->
               let images = List.map image (List.rev lines) in
               if List.exists Option.is_none images then Error "it has a malformed image line"
               else Ok (message, signature, prover, List.map Option.get images)
           | _ -> Error "it has a malformed header")
      | _ -> Error "it is not an image index"

(* Under the shared store's lock: read the indexes not yet read, unless they
   were listed within [rescan_interval], verifying each signature once. *)
let scan store shared =
  if Unix.gettimeofday () -. shared.scanned >= rescan_interval then begin
    shared.scanned <- Unix.gettimeofday ();
    let directory = Filename.concat shared.shared_directory index_directory in
    match Sys.readdir directory with
    | exception Sys_error _ -> ()
    | names ->
        Array.sort String.compare names;
        Array.iter (fun file ->
            if Filename.check_suffix file index_suffix && not (Hashtbl.mem shared.seen file) then begin
              Hashtbl.replace shared.seen file ();
              let where = Filename.concat directory file in
              let refused reason = refuse store where ("its index is refused: " ^ reason) in
              match read_shared where largest_index with
              | None -> ()
              | exception (Refusal.Refused {reason; _} | Sys_error reason) -> refused reason
              | exception Unix.Unix_error (error, _, _) -> refused (Unix.error_message error)
              | Some text ->
                  match parse_index text with
                  | Error reason -> refused reason
                  | Ok (message, signature, prover, images) ->
                      if not (String.equal file (Digest.BLAKE256.to_hex (Digest.BLAKE256.string message) ^ index_suffix)) then
                        refused "its name is not the digest of its text"
                      else if not (String.equal prover Trusted_identity.digest) then
                        refused "another build of the kernel checked its images"
                      else match Builder_signature.verify store.trust ~message ~signature with
                        | Error reason -> refused reason
                        | Ok signer ->
                            List.iter (fun (image, digest, theory) ->
                                let known = Option.value ~default:[] (Hashtbl.find_opt shared.entries image) in
                                Hashtbl.replace shared.entries image ({digest; theory; index_signer = signer} :: known)) images
            end) names
  end

(* Whether this store still admits what an origin vouches for: its own
   checks, or a builder it trusts and has not revoked. *)
let vouched store = function
  | Built -> true
  | Signed {public_key; _} -> Option.is_some (Builder_signature.listed store.trust ~public_key)

let signed_origin (signer : Builder_signature.verified) =
  Signed {builder = signer.builder.principal; public_key = signer.builder.public_key; fingerprint = signer.fingerprint}

(* {2:packs Packs}

   A pack ({!Pack}) holds the images of one library, as this store would
   otherwise read them as loose files, in an index and a few segments in
   the store's [packs] directory, so that a load reads a member without
   opening a file of its own. The store reads, of the packs whose index is
   sealed with this user's secret and that this front end, image format
   and kernel recorded, the latest of each library, and looks there first
   for each image it reads. A member is admitted exactly as the loose image
   it stands for would be, its payload's digest standing for that image's
   seal: it must name the key and theory loaded, and a builder must still
   be trusted if one vouched for it. A member that is refused is not read
   again in this process, and the loose image, if any, is read instead.
   The directory is listed again at most every [rescan_interval] seconds,
   and read again only when it has changed, so that a long-lived process
   reads the packs built after it started. *)

(* The directory of packs, in a local store and in a shared one. *)
let pack_store_directory = "packs"

let pack_directory store = Filename.concat store.directory pack_store_directory

(* The pack directory, created if absent, owned like the store. *)
let make_pack_directory store =
  root store;
  let directory = pack_directory store in
  (try Unix.mkdir directory 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  let stat = Unix.lstat directory in
  if stat.st_kind <> Unix.S_DIR || not (owned stat) then
    Refusal.refuse "the pack directory must be a real owned directory, not writable by other users";
  directory

(* Whether this build reads a pack of this header: one this kernel and
   these formats recorded, and, unless it was copied from a builder whose
   members are looked up by their own file names, this front end. *)
let this_build (header : Pack.header) =
  header.image_format = file_format && header.kernel_format = Kernel.Image.format
  && String.equal header.trusted Trusted_identity.digest

let readable store pack =
  let header = Pack.header pack in
  this_build header && (Option.is_some (Pack.copied pack) || String.equal header.frontend store.frontend)

(* The latest usable pack of each library in the directory, of those built
   here and of those copied, reading only the index files not read before
   as they now are. Packs another build recorded are passed over in
   silence, as they are expected after a rebuild; one that cannot be read
   is refused. The packs built here are looked in first. *)
let scan_packs store directory =
  let packs = store.packs in
  let names = try Sys.readdir directory with Sys_error _ -> [||] in
  let present = Hashtbl.create 8 and latest = Hashtbl.create 8 in
  Array.iter (fun file ->
      if Filename.check_suffix file Pack.suffix && file.[0] <> '.' then
        let path = Filename.concat directory file in
        match Unix.lstat path with
        | exception Unix.Unix_error _ -> ()
        | stat ->
            let stamp = stat.st_mtime, stat.st_ino, stat.st_size in
            let pack = match Hashtbl.find_opt packs.read_packs file with
              | Some (known, pack) when known = stamp -> pack
              | Some _ | None ->
                  (* Reading the header may find an altered block too. *)
                  let pack = match let pack = Pack.read ~secret:store.secret ~max_bytes:store.limits.max_bytes path in
                      if readable store pack then Some pack else None with
                    | pack -> pack
                    | exception Pack.Another_format -> None
                    | exception (Refusal.Refused {reason; _} | Sys_error reason) ->
                        refuse store path ("its pack is refused: " ^ reason); None
                    | exception Unix.Unix_error (error, _, _) ->
                        refuse store path ("its pack is refused: " ^ Unix.error_message error); None in
                  pack in
            Hashtbl.replace present file (stamp, pack);
            Option.iter (fun pack ->
                match (Option.is_some (Pack.copied pack), (Pack.header pack).library) with
                | library ->
                    match Hashtbl.find_opt latest library with
                    | Some (time, identity, _) when (time, identity) >= (stat.st_mtime, Pack.identity pack) -> ()
                    | Some _ | None -> Hashtbl.replace latest library (stat.st_mtime, Pack.identity pack, pack)
                | exception Refusal.Refused {reason; _} -> refuse store path ("its pack is refused: " ^ reason)) pack) names;
  Hashtbl.reset packs.read_packs;
  Hashtbl.iter (Hashtbl.replace packs.read_packs) present;
  Hashtbl.fold (fun library (_, _, pack) found -> (library, pack) :: found) latest []
  |> List.sort (fun (left, _) (right, _) -> compare left right) |> List.map snd

(* Copy into this store the latest pack of each library published in a
   shared store, if this store has no pack of its identity, once its
   signature is verified, which it is at most once a process. A shared
   store's packs are listed again only when their directory has changed.
   One domain copies at a time ({!current_packs}), without the pack lock:
   each segment and then the index is written under a temporary name and
   installed by rename ({!Pack.copy}), so a lookup meanwhile sees the copy
   whole or not at all. Returns how many packs it copied. *)
let copy_shared_packs store =
  let packs = store.packs in
  let copied = ref 0 in
  let locked action = Mutex.protect packs.pack_lock action in
  List.iter (fun shared ->
      let directory = Filename.concat shared.shared_directory pack_store_directory in
      match Unix.stat directory with
      | exception Unix.Unix_error _ -> ()
      | stat ->
          let stamp = stat.st_mtime, stat.st_ino in
          if locked (fun () -> Hashtbl.find_opt packs.shared_listings directory) <> Some stamp then begin
            locked (fun () -> Hashtbl.replace packs.shared_listings directory stamp);
            let refused path reason = refuse store path ("its pack is refused: " ^ reason) in
            let latest = Hashtbl.create 8 in
            Array.iter (fun file ->
                if Filename.check_suffix file Pack.suffix && file.[0] <> '.' then
                  let path = Filename.concat directory file in
                  match let published = Pack.read_published ~max_bytes:store.limits.max_bytes path in
                    let header = Pack.header (Pack.published_pack published) in
                    published, header, (Unix.stat path).st_mtime with
                  | exception Pack.Another_format -> ()
                  | exception (Refusal.Refused {reason; _} | Sys_error reason) -> refused path reason
                  | exception Unix.Unix_error (error, _, _) -> refused path (Unix.error_message error)
                  | published, header, time ->
                      let identity = Pack.identity (Pack.published_pack published) in
                      if not (this_build header) then refused path "another build of the kernel checked its images"
                      else
                        match Hashtbl.find_opt latest header.library with
                        | Some (latest_time, latest_identity, _, _) when (latest_time, latest_identity) >= (time, identity) -> ()
                        | Some _ | None -> Hashtbl.replace latest header.library (time, identity, path, published))
              (try Sys.readdir directory with Sys_error _ -> [||]);
            Hashtbl.iter (fun _ (_, identity, path, published) ->
                let local = Filename.concat (pack_directory store) (identity ^ Pack.suffix) in
                if not (Sys.file_exists local || locked (fun () -> Hashtbl.mem packs.shared_refused identity)) then
                  let give_up reason = locked (fun () -> Hashtbl.replace packs.shared_refused identity ()); refused path reason in
                  match Builder_signature.verify ~namespace:Builder_signature.pack_namespace store.trust
                          ~message:(Pack.message ~trusted:Trusted_identity.digest ~identity) ~signature:(Pack.signature published) with
                  | Error reason -> give_up reason
                  | Ok signer ->
                      match Pack.copy ~secret:store.secret ~directory:(make_pack_directory store) ~origin:(signed_origin signer) published with
                      | _ -> incr copied
                      | exception (Refusal.Refused {reason; _} | Sys_error reason | Invalid_argument reason) -> give_up reason
                      | exception Unix.Unix_error (error, _, _) -> give_up (Unix.error_message error)) latest
          end) store.shared;
  !copied

type installed = { installed_identity : string; installed_path : string; builder : string; fingerprint : string; already : bool }

(* The published pack of a library's sources at this digest, of those in
   the directory that this kernel and these formats recorded, verified and
   copied into this store unless it holds a pack of the same identity; the
   pack another library's fetch copied stays where it is. *)
let install_pack store ~published ~library ~library_digest =
  let candidates = try Sys.readdir published with Sys_error _ -> [||] in
  let found = ref [] and other_builds = ref 0 and unreadable = ref [] in
  Array.iter (fun file ->
      if Filename.check_suffix file Pack.suffix && file.[0] <> '.' then
        let path = Filename.concat published file in
        match let pack = Pack.read_published ~max_bytes:store.limits.max_bytes path in pack, Pack.header (Pack.published_pack pack) with
        | exception Pack.Another_format -> incr other_builds
        | exception (Refusal.Refused {reason; _} | Sys_error reason) -> unreadable := (file ^ ": " ^ reason) :: !unreadable
        | exception Unix.Unix_error (error, _, _) -> unreadable := (file ^ ": " ^ Unix.error_message error) :: !unreadable
        | pack, header when String.equal header.library library && String.equal header.library_digest library_digest ->
            if this_build header then found := (file, path, pack) :: !found else incr other_builds
        | _, _ -> ()) candidates;
  let described = Printf.sprintf "the library %s with the sources %s" library library_digest in
  match List.sort compare !found with
  | [] ->
      Error (if !other_builds > 0 then
               Printf.sprintf "%s has %d published pack%s in %s, but none checked by this kernel (%s) in this image format"
                 described !other_builds (if !other_builds = 1 then "" else "s") published Trusted_identity.digest
             else if !unreadable <> [] then
               Printf.sprintf "no published pack of %s in %s could be read: %s" described published (String.concat "; " (List.rev !unreadable))
             else Printf.sprintf "no pack of %s is published in %s" described published)
  | candidates ->
      (* Any one a trusted builder signed will do: they hold the same
         images if the builders' checks agree. *)
      let refusals = ref [] in
      let rec first = function
        | [] -> Error (Printf.sprintf "no published pack of %s is signed by a trusted builder: %s" described
                         (String.concat "; " (List.rev !refusals)))
        | (file, _, pack) :: rest ->
            let identity = Pack.identity (Pack.published_pack pack) in
            match Builder_signature.verify ~namespace:Builder_signature.pack_namespace store.trust
                    ~message:(Pack.message ~trusted:Trusted_identity.digest ~identity) ~signature:(Pack.signature pack) with
            | Error reason -> refusals := (file ^ ": " ^ reason) :: !refusals; first rest
            | Ok signer ->
                let local = Filename.concat (pack_directory store) (identity ^ Pack.suffix) in
                let builder = signer.builder.principal and fingerprint = signer.fingerprint in
                if Sys.file_exists local then
                  Ok {installed_identity = identity; installed_path = local; builder; fingerprint; already = true}
                else
                  match Pack.copy ~secret:store.secret ~directory:(make_pack_directory store) ~origin:(signed_origin signer) pack with
                  | path -> Ok {installed_identity = identity; installed_path = path; builder; fingerprint; already = false}
                  | exception (Refusal.Refused {reason; _} | Sys_error reason | Invalid_argument reason) ->
                      refusals := (file ^ ": " ^ reason) :: !refusals; first rest
                  | exception Unix.Unix_error (error, _, _) ->
                      refusals := (file ^ ": " ^ Unix.error_message error) :: !refusals; first rest in
      first candidates

(* Under the pack lock: read the store's pack directory again if it has
   changed since it was last read. *)
let scan_local store =
  let packs = store.packs in
  let directory = pack_directory store in
  let listing = match Unix.lstat directory with
    | stat when stat.st_kind = Unix.S_DIR && owned stat -> Some (stat.st_mtime, stat.st_ino)
    | _ -> None
    | exception Unix.Unix_error _ -> None in
  if listing <> packs.listing then (
    packs.listing <- listing;
    packs.readable <- (if Option.is_none listing then [] else scan_packs store directory))

(* The packs to look in, listing their directory again if it is due and
   has changed. The domain that finds a listing due copies the shared
   stores' published packs too, without the pack lock, so that lookups
   meanwhile read the packs already present rather than wait for the copy;
   only the first copy of a process is waited for, since a load starting
   then would otherwise check from source what it is copying. *)
let current_packs store =
  let packs = store.packs in
  let copying = Mutex.protect packs.pack_lock (fun () ->
      let now = Unix.gettimeofday () in
      let copying =
        if now -. packs.pack_scanned < rescan_interval then false
        else begin
          packs.pack_scanned <- now;
          let copying = store.shared <> [] && not packs.copying in
          if copying then packs.copying <- true;
          scan_local store;
          copying
        end in
      while not copying && packs.copying && not packs.copied do Condition.wait packs.copy_ended packs.pack_lock done;
      copying) in
  if not copying then Mutex.protect packs.pack_lock (fun () -> packs.readable)
  else begin
    let copied = ref 0 in
    Fun.protect (fun () -> copied := copy_shared_packs store)
      ~finally:(fun () -> Mutex.protect packs.pack_lock (fun () ->
          (* A pack just copied is read now, whatever the directory's time says. *)
          if !copied > 0 then (packs.listing <- None; scan_local store);
          packs.copying <- false;
          packs.copied <- true;
          Condition.broadcast packs.copy_ended));
    Mutex.protect packs.pack_lock (fun () -> packs.readable)
  end

(* A pack whose index proved altered is read no more in this process. *)
let drop_pack store pack reason =
  refuse store (Pack.path pack) ("its pack is refused: " ^ reason);
  let packs = store.packs in
  Mutex.protect packs.pack_lock (fun () ->
      packs.readable <- List.filter (fun other -> other != pack) packs.readable;
      Hashtbl.filter_map_inplace (fun _ (stamp, known) ->
          Some (stamp, match known with Some other when other == pack -> None | _ -> known)) packs.read_packs)

(* The pack member standing for the image at [slot], if a pack this store
   reads has one it has not refused. *)
let packed store slot =
  let file = filename slot in
  List.find_map (fun pack ->
      match Pack.find pack file with
      | Some rank when not (Mutex.protect store.packs.pack_lock (fun () ->
          Hashtbl.mem store.packs.rejected (Pack.identity pack, rank))) -> Some (pack, rank)
      | Some _ | None -> None
      | exception Refusal.Refused {reason; _} -> drop_pack store pack reason; None) (current_packs store)

(* Whether a pack this store reads, recorded by this front end, has a
   member of this theory checked from exactly this source, with the
   interface digest the check took, that the store has not refused and
   whose origin it still vouches for. The member's image was written by a
   check from that source, which this front end therefore read without
   failure; nothing is admitted on this answer, which only spares a load
   reading what such a check read before. *)
let vouches store name source =
  store.read && not (Kernel.Image.disabled ()) &&
  let name = Theory_name.to_string name and digest = lazy (Digest.BLAKE256.string (Source.text source)) in
  List.exists (fun pack ->
      match
        String.equal (Pack.header pack).frontend store.frontend
        && List.exists (fun rank ->
            Option.is_some (Pack.interface pack rank)
            && String.equal (Pack.source_digest pack rank) (Lazy.force digest)
            && vouched store (Pack.origin pack rank)
            && not (Mutex.protect store.packs.pack_lock (fun () -> Hashtbl.mem store.packs.rejected (Pack.identity pack, rank))))
          (Pack.named pack name)
      with
      | found -> found
      | exception Refusal.Refused {reason; _} -> drop_pack store pack reason; false) (current_packs store)

let reject_member store pack rank ~name reason =
  refuse store name ("its pack member is refused: " ^ reason);
  Mutex.protect store.packs.pack_lock (fun () -> Hashtbl.replace store.packs.rejected (Pack.identity pack, rank) ())

(* A member's payload after [secret_length] bytes of room, as {!read_bytes}
   gives a loose image, and its fields. Its digest was checked as it was
   copied out; what remains of today's rule is that it names this key and
   theory and is a payload and nothing more. *)
let member_payload pack rank ~key ~name =
  let bytes = Pack.payload pack rank ~room:secret_length in
  let body = Bytes.unsafe_to_string bytes in
  let table, kernel, whole, stop = read_payload ~key ~name body ~start:secret_length ~stop:(String.length body) in
  if stop <> String.length body then Refusal.refuse "the pack member has a malformed trailer";
  bytes, (table, kernel, whole), Pack.origin pack rank

let used_pack store pack =
  change store (fun counts -> {counts with packed = counts.packed + 1});
  Mutex.protect store.packs.pack_lock (fun () ->
      let identity = Pack.identity pack in
      let count = match Hashtbl.find_opt store.packs.uses identity with Some (_, count) -> count | None -> 0 in
      Hashtbl.replace store.packs.uses identity (pack, count + 1))

(* The payload of the image at [slot] that this store holds, in a pack or
   as a loose file, and its origin. *)
let stored_payload store ~key ~name slot =
  let from_pack = match packed store slot with
    | None -> None
    | Some (pack, rank) -> (
        match member_payload pack rank ~key ~name with
        | bytes, _, origin -> Some (Bytes.sub_string bytes secret_length (Bytes.length bytes - secret_length), origin)
        | exception (Refusal.Refused _ | Image_codec.Malformed _ | Invalid_argument _) -> None) in
  match from_pack with
  | Some _ -> from_pack
  | None ->
      match read_bytes store slot with
      | Read (bytes, _) -> (
          match unseal ~secret:store.secret ~key ~name bytes with
          | _, _, _, origin, stop -> Some (Bytes.sub_string bytes secret_length (stop - secret_length), origin)
          | exception (Refusal.Refused _ | Image_codec.Malformed _) -> None)
      | Missing | Previously_refused -> None
      | exception (Refusal.Refused _ | Sys_error _ | Unix.Unix_error _) -> None

(* The timings kept with the image at [slot], in a pack or beside a loose file. *)
let stored_timings store slot =
  match packed store slot with
  | Some (pack, rank) -> (try Pack.timings pack rank with Refusal.Refused _ | Invalid_argument _ -> "")
  | None -> timings_text (timings_path store slot)

(* The image at [slot] in the shared stores, if a verified index vouches
   for its exact payload: the payload, its fields and its origin. *)
let shared_image store ~key ~name slot =
  let file = filename slot in
  List.find_map (fun shared ->
      let vouched digest =
        let matching () =
          List.find_opt (fun entry -> String.equal entry.digest digest && String.equal entry.theory name)
            (Option.value ~default:[] (Hashtbl.find_opt shared.entries file)) in
        Mutex.protect shared.shared_lock (fun () ->
            match matching () with
            | Some _ as found -> found
            | None -> scan store shared; matching ()) in
      let where = Filename.concat shared.shared_directory file in
      try
        match read_shared where store.limits.max_bytes with
        | None -> None
        | Some payload ->
            match vouched (Digest.BLAKE256.string payload) with
            | None -> refuse store name ("no index a trusted builder signed vouches for " ^ where); None
            | Some entry ->
                let table, kernel, whole, stop = read_payload ~key ~name payload ~start:0 ~stop:(String.length payload) in
                if stop <> String.length payload then Refusal.refuse "the shared image has a malformed trailer";
                Some (payload, (table, kernel, whole), signed_origin entry.index_signer)
      with
      | Refusal.Refused {reason; _} | Sys_error reason | Image_codec.Malformed reason -> refuse store name reason; None
      | Unix.Unix_error (error, _, _) -> refuse store name (where ^ ": " ^ Unix.error_message error); None)
    store.shared

(* Copy a shared image into this store, sealed with this user's secret and
   naming its builder, and return it decoded. A copy that cannot be written
   is still used, and looked for in the shared store again next time. *)
let copy_shared store ~name slot (payload, (table, kernel, whole), origin) =
  let buffer = Buffer.create (String.length payload) in
  Buffer.add_string buffer payload;
  (match write_file store (path store slot) (seal_image ~secret:store.secret ~origin buffer) with
   | () -> ()
   | exception (Refusal.Refused {reason; _} | Sys_error reason) -> refuse store name ("copying its signed image: " ^ reason)
   | exception Unix.Unix_error (error, _, _) -> refuse store name ("copying its signed image: " ^ Unix.error_message error));
  decoded table kernel whole origin

(* The signed image this store would admit at [slot], its own copy or a
   shared one, as its payload and origin, for {!compare_images}. *)
let signed_payload store ~key ~name slot =
  let own = match stored_payload store ~key ~name slot with
    | Some (payload, (Signed _ as origin)) when vouched store origin -> Some (payload, origin)
    | Some (_, (Signed _ | Built)) | None -> None in
  match own with
  | Some _ -> own
  | None -> Option.map (fun (payload, _, origin) -> payload, origin) (shared_image store ~key ~name slot)

(* Why a signed image differs from the one a fresh check of the same theory
   writes, if it does. Their theorems are always compared; what their
   records say of the theory only when the same front end wrote both, since
   another front end may record the same theory differently. *)
let compare_images ~key ~name ~fresh ~signed =
  let parse text = read_payload ~key ~name text ~start:0 ~stop:(String.length text) in
  match parse fresh, parse signed with
  | exception (Refusal.Refused {reason; _} | Image_codec.Malformed reason) -> Some ("it cannot be read: " ^ reason)
  | (fresh_table, fresh_kernel, fresh_whole, _), (table, kernel, whole, _) ->
      let listed project table = List.sort compare (Hashtbl.fold (fun position stored found -> (position, project stored) :: found) table []) in
      if listed (fun stored -> stored.index) fresh_table <> listed (fun stored -> stored.index) table
         || not (String.equal fresh_kernel kernel) then Some "its theorems differ from those a fresh check proves"
      else match fresh_whole, whole with
        | Whole {frontend; contents}, Whole {frontend = signed_frontend; contents = signed_contents}
          when String.equal frontend signed_frontend ->
            let rest stored = stored.occurrences, stored.methods in
            if not (String.equal contents signed_contents) || listed rest fresh_table <> listed rest table then
              Some "its record of the theory differs from a fresh check's"
            else None
        | (Whole _ | Fallback _), (Whole _ | Fallback _) -> None

(* {2 Keys} *)

let digest fields =
  let buffer = Buffer.create 256 in
  List.iter (add_string buffer) fields;
  Digest.BLAKE256.string (Buffer.contents buffer)

(* Whole records from different front ends may share the same proof key.
   This extra slot never replaces the portable record at that key. *)
let frontend_slot store key = Variant {key; frontend = digest ["graded-theory-image-frontend-slot"; store.frontend]}

let builtin_key name = digest ["graded-builtin-theory"; Theory_name.to_string name; Trusted_identity.digest]

let theory_key ~base ~name ~source_digest ~imports =
  let imports = List.sort (fun (left, _) (right, _) -> String.compare left right) imports in
  digest (["graded-theory-image"; string_of_int file_format; string_of_int Kernel.Image.format;
           Trusted_identity.digest; base; Theory_name.to_string name; source_digest;
           string_of_int (List.length imports)]
          @ List.concat_map (fun (name, key) -> [name; key]) imports)

(* An import is named by what its importers can observe of it: its
   interface digest, when the load took it, else its source; with the keys
   of its own imports, which it may re-export. So an import rechecked with
   an unchanged interface leaves its importers' keys, and their images,
   as they were. *)
let import_key ~base ~name ~interface ~source ~imports =
  let own = match interface with
    | Some (Some digest) -> ["interface"; digest]
    | Some None | None -> ["source"; Digest.BLAKE256.string source] in
  let imports = List.sort (fun (left, _) (right, _) -> String.compare left right) imports in
  digest (["graded-theory-import"; string_of_int file_format; string_of_int Kernel.Image.format;
           Trusted_identity.digest; base; Theory_name.to_string name] @ own
          @ string_of_int (List.length imports) :: List.concat_map (fun (name, key) -> [name; key]) imports)

(* The key and whether it is final: one that named an import by its source
   only because its digest was not yet taken is not remembered, since a
   later lookup, after the load takes it, names the import by its digest. *)
let rec identity_key store ~base depth identity =
  if depth > 4096 then None, true else
  match Mutex.protect store.lock (fun () -> Keys.find_opt store.keys identity) with
  | Some key -> key, true
  | None ->
      let key, final = match L.identity_view identity with
        | L.Builtin_source name -> Some (builtin_key name), true
        | Checked_source {reusable = false; _} -> None, true
        | Checked_source {name; source; imports; reusable = true; interface} ->
            let imports = List.map (fun identity ->
                let name = match L.identity_view identity with
                  | L.Builtin_source name | Checked_source {name; _} -> Theory_name.to_string name in
                let key, final = identity_key store ~base (depth + 1) identity in
                Option.map (fun key -> name, key) key, final) imports in
            let final = Option.is_some interface && List.for_all snd imports in
            if List.exists (fun (key, _) -> Option.is_none key) imports then None, final
            else Some (import_key ~base ~name ~interface ~source:(Source.text source)
                         ~imports:(List.map (fun (key, _) -> Option.get key) imports)), final in
      if final then
        Mutex.protect store.lock (fun () ->
            if Keys.length store.keys >= 65536 then Keys.clean store.keys;
            Keys.replace store.keys identity key);
      key, final

(* The keys of an identity's imports, by name, if each has one. *)
let import_keys store ~base imports =
  let keys = List.map (fun (name, identity) ->
      Option.map (fun key -> Theory_name.to_string name, key) (fst (identity_key store ~base 1 identity))) imports in
  if List.exists Option.is_none keys then None else Some (List.map Option.get keys)

(* Remember, by its image key, the interface digest the loader took of each
   import, the first time a session names it, for the packs this store
   builds ({!pack}). *)
let remember_interfaces store ~base imports =
  List.iter (fun identity ->
      match L.identity_view identity with
      | L.Builtin_source _ | Checked_source {reusable = false; _} | Checked_source {interface = None; _} -> ()
      | Checked_source {name; source; imports; reusable = true; interface = Some taken} ->
          if not (Mutex.protect store.lock (fun () -> Keys.mem store.interfaced identity)) then begin
            let named = List.map (fun identity -> match L.identity_view identity with
                | L.Builtin_source name | Checked_source {name; _} -> name, identity) imports in
            Option.iter (fun keys ->
                let key = theory_key ~base ~name ~source_digest:(Digest.BLAKE256.string (Source.text source)) ~imports:keys in
                Mutex.protect store.lock (fun () ->
                    if Hashtbl.length store.interfaces >= store.limits.max_files then Hashtbl.reset store.interfaces;
                    if Keys.length store.interfaced >= 65536 then Keys.clean store.interfaced;
                    Hashtbl.replace store.interfaces key taken;
                    Keys.replace store.interfaced identity ())) (import_keys store ~base named)
          end) imports

(* {2:pointers Proof pointers}

   A stored theorem replaces a proof only once it certifies the obligation
   the current source states, elaborated afresh over the current imports,
   and the kernel refuses one that used a declaration whose meaning has
   changed since. Its imports' interfaces, which an image's key binds, are
   needed only to install a whole record over the join it was recorded
   against. So that a change to an import's interface does not cost every
   importer all its proofs, each image written also writes a proof pointer:
   a file named by the digest of the formats, the kernel, the base, the
   theory's name and the digest of its exact source, which names the key of
   the latest image written for that source. A theory with no image at its
   key follows its pointer and is offered that image's obligations, never
   its whole record. The pointer is sealed with the user's secret, as images
   are; it only chooses an image, whose own seal, theory and theorems are
   checked as any other's. *)

let pointer_key ~base ~name ~source_digest =
  digest ["graded-theory-proof-pointer"; string_of_int file_format; string_of_int Kernel.Image.format;
          Trusted_identity.digest; base; Theory_name.to_string name; source_digest]

let pointer_path store pointer = Filename.concat store.directory (Digest.BLAKE256.to_hex pointer ^ pointer_suffix)

(* The magic line, the pointer's own key, the image key it names, and the
   digest of the secret followed by those: [pointer_length] bytes. *)
let pointer_bytes ~secret ~pointer ~target =
  let body = pointer_magic ^ pointer ^ target in
  body ^ Digest.BLAKE256.string (secret ^ body)

(* The image key a pointer names, if the pointer is a private regular file
   of this user sealed with its secret for this pointer key. *)
let read_pointer store pointer =
  let path = pointer_path store pointer in
  match Unix.lstat path with
  | stat when regular stat && stat.st_size = pointer_length -> (
      match In_channel.with_open_bin path In_channel.input_all with
      | text when String.length text = pointer_length ->
          let body = String.sub text 0 (pointer_length - digest_length) in
          let magic = String.length pointer_magic in
          if String.starts_with ~prefix:pointer_magic text
             && String.equal (String.sub text magic digest_length) pointer
             && String.equal (String.sub text (pointer_length - digest_length) digest_length)
                  (Digest.BLAKE256.string (store.secret ^ body))
          then Some (String.sub text (magic + digest_length) digest_length)
          else None
      | _ -> None
      | exception Sys_error _ -> None)
  | _ -> None
  | exception Unix.Unix_error _ -> None

let write_pointer store ~pointer ~target =
  try write_file store (pointer_path store pointer) (pointer_bytes ~secret:store.secret ~pointer ~target)
  with Unix.Unix_error _ | Sys_error _ | Refusal.Refused _ -> ()

(* The image a theory's pointer names at another key than [key], read
   from this store, with the slot it was read at and its size: its
   obligations are offered, as the caller makes sure. *)
let pointed_image store ~pointer ~key ~name =
  match read_pointer store pointer with
  | Some target when not (String.equal target key) ->
      let read slot =
        match read_bytes store slot with
        | Read (bytes, _) -> (
            match decode ~secret:store.secret ~key:target ~name bytes with
            | image when vouched store image.origin -> Some (image, slot, Bytes.length bytes - secret_length)
            | _ -> None
            | exception (Refusal.Refused _ | Image_codec.Malformed _) -> None)
        | Missing | Previously_refused -> None
        | exception (Refusal.Refused _ | Sys_error _ | Unix.Unix_error _) -> None in
      (match read (Portable target) with
       | Some _ as found -> found
       | None -> read (frontend_slot store target))
  | Some _ | None -> None

(* The key of the theory a session is for, the digest of its source and its
   proof pointer. *)
let key store (input : L.verification_input) =
  let base = match L.identity_view (snd input.verification_base) with
    | L.Builtin_source name -> builtin_key name
    | Checked_source _ -> invalid_arg "theory image: the loader's base must be built in" in
  remember_interfaces store ~base (List.map (fun (_, _, identity) -> identity) input.verification_imports);
  Option.map (fun imports ->
      let name = input.verification_document.name in
      let source_digest = Digest.BLAKE256.string (Source.text input.verification_document.source) in
      theory_key ~base ~name ~source_digest ~imports, source_digest, pointer_key ~base ~name ~source_digest)
    (import_keys store ~base (List.map (fun (name, _, identity) -> name, identity) input.verification_imports))

(* {2 Encoding and writing in the background}

   A checked theory's image is encoded off its check: {!submit} hands an
   encoder domain of the store a closure over what the image needs and
   returns at once, so that a theory is accepted however long its image
   takes to encode. The encoder queues the bytes for the writer domain.
   At most [max_encoders] encoder domains are spawned, each when work
   awaits and none is free, and they live until {!close}. They are not
   theory workers ({!Theory_scheduler}): their encoding runs beside the
   checks, not counted against the cores. A deferred job retains its
   checked theory until it is encoded, so at most twice as many images as
   may encode at once ({!encoders}) are deferred, running or awaiting their
   turn; a theory completing beyond that encodes its image on its own check,
   as when no encoder domain can be spawned. *)

(* The writer domain, or an encoder when there is none, writes an image and
   accounts for it. *)
let write store job =
  let outcome = match write_bytes store job.job_location ~timings:job.timings job.bytes with
    | () ->
        Option.iter (fun pointer ->
            let target = match job.job_location with Portable key | Variant {key; _} -> key in
            write_pointer store ~pointer ~target) job.job_pointer;
        Ok ()
    | exception (Refusal.Refused {reason; _} | Sys_error reason | Invalid_argument reason) -> Error reason
    | exception Unix.Unix_error (error, operation, _) -> Error (operation ^ ": " ^ Unix.error_message error) in
  let housekeep = Mutex.protect store.lock (fun () ->
      store.writing <- false;
      store.queued_bytes <- store.queued_bytes - String.length job.bytes;
      (match outcome with
       | Ok () -> store.counts <- {store.counts with writes = store.counts.writes + 1;
                                                   bytes_written = store.counts.bytes_written + String.length job.bytes}
       | Error _ -> store.counts <- {store.counts with write_failures = store.counts.write_failures + 1});
      store.since_housekeeping <- store.since_housekeeping + 1;
      Condition.broadcast store.wake;
      if store.since_housekeeping >= 1024 then (store.since_housekeeping <- 0; true) else false) in
  Result.iter_error (fun reason -> refuse store job.job_name ("writing its image: " ^ reason)) outcome;
  if housekeep && store.housekeeping then (try housekeeping store with _ -> ())

let rec writing store =
  let job = Mutex.protect store.lock (fun () ->
      let rec next () =
        if not (Queue.is_empty store.jobs) then (store.writing <- true; Some (Queue.take store.jobs))
        else if store.stopping then None
        else (Condition.wait store.wake store.lock; next ()) in
      next ()) in
  match job with
  | None -> ()
  | Some job -> write store job; writing store

(* Admit an encoder only while the retained byte queue has room and fewer
   than [max_encoders] encode, or than one while memory is pressured
   ({!Runtime_memory.pressured}), whether it encodes on an encoder domain or
   on its check. The size of an image is known only after encoding, so the
   images being encoded may take the queue over its allowance; no other
   encoder starts until the writer brings it below the bound. Thus retained
   encoded images are bounded by the allowance plus [max_encoders] images,
   each bounded by [max_bytes]. Each encoder encodes its own theory with its
   own tables, so that an image is the same bytes however many are encoded
   beside it, and on whichever domain. Every change that may admit an
   encoder broadcasts [wake]; one of pressure never prevents every encoder
   from running. *)
let encoders store = if Runtime_memory.pressured () then 1 else store.limits.max_encoders

let admissible store =
  store.encoders < encoders store && not (Option.is_none store.worker && store.writing)
  && store.queued_bytes < store.limits.max_queued_bytes

(* Under the lock, once an encoder has finished: queue its image for the
   writer, spawning the writer if there is none, or, if it cannot be
   spawned, claim the write for the encoder. A stopping store drops it. *)
let encoded store job =
  store.encoders <- store.encoders - 1;
  Condition.broadcast store.wake;
  match job with
  | None -> None
  | Some _ when store.stopping -> None
  | Some job ->
      if Option.is_none store.worker then (
        match Domain_budget.spawn (fun () -> writing store) with
        | domain -> store.worker <- Some domain
        | exception _ -> ());
      store.queued_bytes <- store.queued_bytes + String.length job.bytes;
      store.counts <- {store.counts with peak_queued_bytes = max store.counts.peak_queued_bytes store.queued_bytes};
      match store.worker with
      | Some _ -> Queue.add job store.jobs; Condition.broadcast store.wake; None
      | None -> store.writing <- true; Some job

(* A deferred image belongs to a theory already accepted, so nothing its
   check meets stops it: it runs under a control of its own, which the
   kernel's encoding polls as it charges each node it writes. That control
   stops it once it has run [max_encode_seconds], so that no encoder domain
   is held indefinitely; closing the store waits for it, as for every image
   submitted. Memory exhaustion also aborts it, since an image is built
   whole in memory beside the checks still running. The theory then only
   lacks its image, which is counted as a write failure and refused, as is
   any other exception, so that an encoder domain never dies holding its
   admission. *)
let run_deferred store deferred =
  let deadline = Unix.gettimeofday () +. store.limits.max_encode_seconds in
  let cancelled () = Unix.gettimeofday () > deadline in
  match Search_control.observe (Search_control.start {Search_control.default with cancelled}) deferred.encode_deferred with
  | job -> job
  | exception exn ->
      let reason = match exn with
        | Search_control.Cancelled ->
            Printf.sprintf "it took longer than its allowance of %g seconds" store.limits.max_encode_seconds
        | Search_control.Resource_limit {message = reason; _} | Refusal.Refused {reason; _} | Invalid_argument reason -> reason
        | exn -> Printexc.to_string exn in
      change store (fun counts -> {counts with write_failures = counts.write_failures + 1});
      refuse store deferred.deferred_name ("encoding its image: " ^ reason);
      None

(* An encoder domain, which drops its caches before it takes each image:
   they belong to the theory it last encoded. *)
let rec encoding store =
  let next = Domain_budget.idle (fun () ->
      Mutex.protect store.lock (fun () ->
          let rec next () =
            if store.stopping then None
            else if not (Queue.is_empty store.deferred) && admissible store then (
              store.encoders <- store.encoders + 1;
              store.deferring <- store.deferring + 1;
              Some (Queue.take store.deferred))
            else (Condition.wait store.wake store.lock; next ()) in
          next ())) in
  match next with
  | None -> ()
  | Some deferred ->
      let job = run_deferred store deferred in
      let claimed = Mutex.protect store.lock (fun () ->
          store.deferring <- store.deferring - 1;
          encoded store job) in
      Option.iter (write store) claimed;
      encoding store

(* Under the lock: whether a theory's image is deferred to an encoder
   domain, spawning one if every one spawned is busy and fewer than
   [max_encoders] are. *)
let defer store ~name encode =
  if Queue.length store.deferred + store.deferring >= 2 * encoders store then false
  else (
    let spawned = List.length store.encoder_domains in
    if spawned - store.deferring <= Queue.length store.deferred && spawned < store.limits.max_encoders then (
      match Domain_budget.spawn (fun () -> encoding store) with
      | domain -> store.encoder_domains <- domain :: store.encoder_domains
      | exception _ -> ());
    if store.encoder_domains = [] then false
    else (
      Queue.add {deferred_name = name; encode_deferred = encode} store.deferred;
      Condition.broadcast store.wake;
      true))

(* A theory's image encoded on its check, waiting for admission: the check
   waiting for its turn polls its control every few milliseconds, so that it
   notices cancellation and memory exhaustion while other images are
   encoded and written, and waits as a {!Theory_scheduler.blocking} wait, so
   that its worker is not counted against the cores meanwhile. The check is
   not finished until its image is encoded, so its cancellation stops this
   encoding too. *)
let encode_on_check store ~control encode =
  let attempt () =
    (* A cancellation callback is external code and must not run under the
       store lock: it may inspect status, including this store's. *)
    Search_control.poll control;
    Mutex.protect store.lock (fun () ->
        if store.stopping then Some false
        else if admissible store then (store.encoders <- store.encoders + 1; Some true)
        else None) in
  let rec wait () = match attempt () with
    | Some admitted -> admitted
    | None -> Unix.sleepf 0.005; wait () in
  let admitted = match attempt () with
    | Some admitted -> admitted
    | None -> Theory_scheduler.blocking wait in
  if admitted then
    match Search_control.observe control encode with
    | job -> Option.iter (write store) (Mutex.protect store.lock (fun () -> encoded store job))
    | exception exn ->
        Mutex.protect store.lock (fun () ->
            store.encoders <- store.encoders - 1;
            Condition.broadcast store.wake);
        raise exn

let submit store ~control ~name encode =
  match Mutex.protect store.lock (fun () ->
      if store.stopping then `Dropped
      else if defer store ~name encode then `Deferred
      else `On_check) with
  | `Dropped | `Deferred -> ()
  | `On_check -> encode_on_check store ~control encode

(* {2 Check durations}

   How long each theory's latest check took, kept beside the images, so that
   a later load, in this process or another, can schedule the theories that
   take longest first ({!Theory_loader.create}'s [recorded]). One line a
   theory, its name and milliseconds separated by a tab. The file is only a
   hint: one that is missing, too large, not this user's, or has malformed
   lines is read as far as it is usable. *)
let seconds_file = "check-seconds.tsv"
let seconds_bytes = 8 * 1024 * 1024

(* A process that keeps loading writes the record at most once a minute,
   and a batch command once more when it drains the store. *)
let seconds_interval = 60.

let read_seconds directory =
  let table = Hashtbl.create 1024 in
  (try
     let path = Filename.concat directory seconds_file in
     let stat = Unix.lstat path in
     if regular stat && stat.st_size <= seconds_bytes then
       String.split_on_char '\n' (In_channel.with_open_bin path In_channel.input_all)
       |> List.iter (fun line -> match String.split_on_char '\t' line with
           | [name; milliseconds] when name <> "" -> (
               match int_of_string_opt milliseconds with
               | Some milliseconds when milliseconds >= 0 -> Hashtbl.replace table name (float_of_int milliseconds /. 1000.)
               | Some _ | None -> ())
           | _ -> ())
   with Sys_error _ | Unix.Unix_error _ -> ());
  table

(* Write the record if it changed, unless it was written within [interval]
   seconds. Other processes may have written the file since this store read
   it, so it is read again just before it is replaced: it keeps this store's
   entry for each theory the store recorded since it was opened, and the
   file's for every other. This store's entries are taken under the lock;
   the file is read and written outside it. *)
let write_seconds ?(interval = 0.) store =
  let own = Mutex.protect store.lock (fun () ->
      if store.seconds_changed && Unix.gettimeofday () -. store.seconds_written >= interval then (
        store.seconds_changed <- false;
        store.seconds_written <- Unix.gettimeofday ();
        Some (Hashtbl.fold (fun name () own -> (name, Hashtbl.find store.seconds name) :: own) store.recorded []))
      else None) in
  Option.iter (fun own ->
      try
        let merged = read_seconds store.directory in
        List.iter (fun (name, seconds) -> Hashtbl.replace merged name seconds) own;
        let lines = Hashtbl.fold (fun name seconds lines ->
            Printf.sprintf "%s\t%d\n" name (int_of_float (Float.round (seconds *. 1000.))) :: lines) merged [] in
        root store;
        let temporary = Filename.concat store.directory
            (Printf.sprintf "%s%d-%d-seconds" temporary_prefix (Unix.getpid ()) (Domain.self () :> int)) in
        match with_descriptor temporary [Unix.O_WRONLY; O_CREAT; O_TRUNC; O_CLOEXEC] 0o600 (fun descriptor ->
            let text = String.concat "" (List.sort compare lines) in
            let rec drain offset =
              if offset < String.length text then
                drain (offset + Unix.write_substring descriptor text offset (String.length text - offset)) in
            drain 0; Unix.rename temporary (Filename.concat store.directory seconds_file)) with
        | () -> ()
        | exception error -> (try Unix.unlink temporary with Unix.Unix_error _ -> ()); raise error
      with Unix.Unix_error _ | Sys_error _ | Refusal.Refused _ ->
        (* A record that cannot be written leaves the next load to weigh
           theories by their sources; it is no failure of this one. *)
        Mutex.protect store.lock (fun () -> store.seconds_changed <- true)) own

let record_seconds store name seconds =
  Mutex.protect store.lock (fun () ->
      if Hashtbl.mem store.seconds name || Hashtbl.length store.seconds < store.limits.max_files then (
        Hashtbl.replace store.seconds name seconds;
        Hashtbl.replace store.recorded name ();
        store.seconds_changed <- true));
  write_seconds ~interval:seconds_interval store

let recorded_seconds store name =
  Mutex.protect store.lock (fun () -> Hashtbl.find_opt store.seconds (Theory_name.to_string name))

let recorded_bytes store ~base name source =
  let base = builtin_key base in
  let pointer = pointer_key ~base ~name ~source_digest:(Digest.BLAKE256.string (Source.text source)) in
  match read_pointer store pointer with
  | None -> None
  | Some target ->
      List.find_map (fun location ->
          match Unix.lstat (path store location) with
          | stat when regular stat -> Some stat.st_size
          | _ -> None
          | exception Unix.Unix_error _ -> None)
        [Portable target; frontend_slot store target]

(* {2 What the stored proofs used}

   Each image names, after its theory, the methods its proofs called and
   the engines they entered, and the file beside it how long they took.
   {!proof_usages} reads that summary from the head of each image, without
   its seal, and the total from its timings: like the check durations, they
   only select theories to check, and admit nothing. *)
type proof_usage = { theory : string; methods : string list; proof_seconds : float; check_seconds : float option }

(* The summary at the head of an image of [size] bytes, if it is one of
   this format; raises [Exit] or {!Image_codec.Malformed} when the head
   ends before the summary does. *)
let usage_of_head head ~size ~timings =
  let position = ref 0 in
  let int () = Image_codec.integer head position in
  let raw count =
    if count > String.length head - !position then raise Exit;
    let text = String.sub head !position count in
    position := !position + count; text in
  if not (String.equal (raw (String.length magic)) magic) || int () <> file_format then None
  else (
    ignore (raw digest_length);
    let theory = raw (int ()) in
    let count = int () in
    if count > size then None
    else
      let methods = List.init count (fun _ -> raw (int ())) in
      let milliseconds, _ = parse_timings (timings ()) in
      Some {theory; methods; proof_seconds = float_of_int milliseconds /. 1000.; check_seconds = None})

(* The summary of each member of the packs in the store's directory, with
   the time its index was written. *)
let pack_usages ~max_bytes directory =
  let packs = Filename.concat directory pack_store_directory in
  match Sys.readdir packs with
  | exception Sys_error _ -> []
  | names ->
      Array.to_list names |> List.concat_map (fun name ->
          if not (Filename.check_suffix name Pack.suffix) || name.[0] = '.' then []
          else
            let path = Filename.concat packs name in
            match Pack.read_unsealed ~max_bytes path, (Unix.lstat path).st_mtime with
            | exception (Refusal.Refused _ | Pack.Another_format | Sys_error _ | Unix.Unix_error _) -> []
            | pack, written ->
                List.filter_map (fun rank ->
                    match Pack.payload pack rank ~room:0 with
                    | payload ->
                        let head = Bytes.unsafe_to_string payload in
                        Option.map (fun usage -> usage, written)
                          (usage_of_head head ~size:(String.length head) ~timings:(fun () -> Pack.timings pack rank))
                    | exception (Refusal.Refused _ | Image_codec.Malformed _ | Exit | Invalid_argument _) -> None)
                  (List.init (Pack.members pack) Fun.id))

(* The head of an image read so far: at first a few kilobytes, and more
   when the summary runs on, within the image's size bound. *)
let usage_of_file ~max_bytes path =
  match Unix.lstat path with
  | exception Unix.Unix_error _ -> None
  | stat when not (regular stat) || stat.st_size > max_bytes -> None
  | stat ->
      let read count =
        with_descriptor path [Unix.O_RDONLY; O_CLOEXEC] 0 (fun descriptor ->
            let head = Bytes.create count in
            let rec fill offset =
              if offset >= count then offset
              else match Unix.read descriptor head offset (count - offset) with
                | 0 -> offset
                | read -> fill (offset + read) in
            Bytes.sub_string head 0 (fill 0)) in
      let parse head = usage_of_head head ~size:stat.st_size ~timings:(fun () -> timings_text (timings_filename path)) in
      (* A summary longer than the head read is read again, whole. *)
      let rec attempt count =
        match parse (read count) with
        | usage -> Option.map (fun usage -> usage, stat.st_mtime) usage
        | exception (Exit | Image_codec.Malformed _) when count < stat.st_size -> attempt (min stat.st_size (count * 16))
        | exception (Exit | Image_codec.Malformed _) -> None in
      try attempt (min stat.st_size 16384) with Unix.Unix_error _ | Sys_error _ -> None

let proof_usages ?(limits = default_limits) ~directory () =
  let latest = Hashtbl.create 1024 in
  let note ((usage : proof_usage), used) =
    match Hashtbl.find_opt latest usage.theory with
    | Some (_, known) when known >= used -> ()
    | Some _ | None -> Hashtbl.replace latest usage.theory (usage, used) in
  (match Sys.readdir directory with
   | exception Sys_error _ -> ()
   | names ->
       Array.iter (fun name ->
           if Filename.check_suffix name suffix then
             Option.iter note (usage_of_file ~max_bytes:limits.max_bytes (Filename.concat directory name))) names);
  List.iter note (pack_usages ~max_bytes:limits.max_bytes directory);
  let seconds = read_seconds directory in
  Hashtbl.fold (fun theory (usage, _) usages ->
      {usage with check_seconds = Hashtbl.find_opt seconds theory} :: usages) latest []
  |> List.sort (fun (left : proof_usage) (right : proof_usage) ->
      match Float.compare right.proof_seconds left.proof_seconds with
      | 0 -> String.compare left.theory right.theory
      | order -> order)

let settled store =
  store.encoders = 0 && not store.writing && Queue.is_empty store.jobs && Queue.is_empty store.deferred

let drain store =
  Mutex.protect store.lock (fun () ->
      while not (settled store) do Condition.wait store.wake store.lock done);
  write_seconds store

let close store =
  let domains = Mutex.protect store.lock (fun () ->
      while not (settled store) do Condition.wait store.wake store.lock done;
      store.stopping <- true;
      Condition.broadcast store.wake;
      let domains = Option.to_list store.worker @ store.encoder_domains in
      store.worker <- None;
      store.encoder_domains <- [];
      domains) in
  List.iter (fun domain -> try Domain.join domain with _ -> ()) domains;
  write_seconds store

let open_store ~secret ~frontend ?(limits = default_limits) ?(read = true) ?housekeeping:(tidy = true)
    ?(trust = Builder_signature.none) ?(shared = []) ?(compare = false) ~directory () =
  if String.length secret <> secret_length then invalid_arg "theory image secret must be 32 bytes";
  if compare && read then invalid_arg "a theory image store that compares signed images reads none";
  if limits.max_bytes < 1 || limits.max_files < 1 || limits.max_total_bytes < 1 || limits.max_queued_bytes < 1
     || limits.max_encoders < 1 || not (limits.max_encode_seconds > 0.) then
    invalid_arg "theory image allowances must be positive";
  if directory = "" then invalid_arg "theory image store directory must be nonempty";
  let directory = absolute directory in
  let shared = List.map open_shared shared in
  let root = make_root directory in
  let store = {directory; secret; frontend; limits; read; housekeeping = tidy; lock = Mutex.create (); root; counts = empty;
               recent = []; keys = Keys.create 1024; refused_variants = Hashtbl.create 16;
               jobs = Queue.create (); wake = Condition.create (); worker = None; deferred = Queue.create ();
               encoder_domains = []; stopping = false; encoders = 0; deferring = 0;
               writing = false; queued_bytes = 0; since_housekeeping = 0; housekeeping_lock = Mutex.create ();
               headers = Hashtbl.create 1024; seconds = read_seconds directory; recorded = Hashtbl.create 64; seconds_changed = false;
               seconds_written = neg_infinity; trust; shared; compare; sessions = Hashtbl.create 64;
               interfaces = Hashtbl.create 64; measured_interfaces = Hashtbl.create 64; interfaced = Keys.create 64; exact = Hashtbl.create 64;
               packs = {pack_lock = Mutex.create (); pack_scanned = neg_infinity; listing = None; readable = [];
                        read_packs = Hashtbl.create 8; rejected = Hashtbl.create 8; uses = Hashtbl.create 4;
                        shared_listings = Hashtbl.create 2; shared_refused = Hashtbl.create 2; copying = false;
                        copied = false; copy_ended = Condition.create ()};
               trusted = Hashtbl.create 4; comparisons = []; fetches = []} in
  if tidy then (try housekeeping store with _ -> ());
  store

(* The identity of the front end that writes and installs whole records
   under a parse allowance [setting]: a whole record stands in for parsing
   its theory, which the allowance decides as much as the front end's code
   does. *)
let frontend_identity setting =
  digest ["graded-theory-image-frontend"; Frontend_identity.digest; Parse_allowance.variable; setting]

let create ~secret ?limits ?read ?housekeeping ?trust ?shared ?compare ~directory () =
  ignore (authority ());
  open_store ~secret ~frontend:(frontend_identity Parse_allowance.setting) ?limits ?read ?housekeeping ?trust ?shared ?compare
    ~directory ()

let default_cache root =
  let absolute path = if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path in
  let start = try Unix.realpath root with Unix.Unix_error _ -> absolute root in
  let rec project directory =
    if Sys.file_exists (Filename.concat directory "dune-project") then Some directory else
    let parent = Filename.dirname directory in
    if parent = directory then None else project parent in
  let under base = List.fold_left Filename.concat base ["graded"; "proofs"] in
  match project start with
  | Some project -> under (List.fold_left Filename.concat project ["_build"; "cache"])
  | None ->
      let variable name = match Sys.getenv_opt name with
        | Some path when not (Filename.is_relative path) -> Some path | _ -> None in
      match variable "XDG_CACHE_HOME", variable "HOME" with
      | Some base, _ -> under base
      | None, Some home -> under (Filename.concat home ".cache")
      | None, None -> under (List.fold_left Filename.concat start ["_build"; "cache"])

(* {2 Sessions} *)

let now () = Unix.gettimeofday ()

(* A theory checked from source for a reason its image recorded, or would. *)
let fallback store reason =
  change store (fun counts ->
      let fallbacks = match List.assoc_opt reason counts.fallbacks with
        | Some count -> (reason, count + 1) :: List.remove_assoc reason counts.fallbacks
        | None -> (reason, 1) :: counts.fallbacks in
      {counts with fallbacks})

(* The whole theory, over the theory its imports joined: its declarations
   made by the kernel from the image, then everything else read back. *)
let install ~imported_theory ~results (document : Theory_syntax.t) contents initial =
  let kernel, payload = Image_codec.kernel contents in
  let stages = Kernel.Image.stages (authority ()) (Theory.signature initial) (Image_codec.decoded kernel) in
  let reader = Image_codec.reader ~authority:(authority ()) ~source:document.source ~imported_theory kernel stages payload in
  let theory = Theory.read_image reader initial in
  (* Its documentation is resolved again, over the theory its imports joined. *)
  ignore (Theory_document.read_resolution reader);
  (* What its pages show of each command, for a reader that shows them. *)
  let results = if results then Theory_document.read_presentation reader document theory
    else (Image_codec.skip_rest reader; []) in
  Image_codec.finish reader;
  Theory_document.installed ~results document ~initial theory

(* The theory installed over {!Theory.export_join} of its imports, whose
   names its documentation cannot be resolved against: it is resolved as
   recorded, where that is how resolving it again would resolve it. *)
let install_exported ~imported_theory ~linked (document : Theory_syntax.t) contents view =
  let kernel, payload = Image_codec.kernel contents in
  let stages = Kernel.Image.stages (authority ()) (Theory.signature view) (Image_codec.decoded kernel) in
  let reader = Image_codec.reader ~authority:(authority ()) ~source:document.source ~imported_theory kernel stages payload in
  let theory = Theory.read_image reader view in
  let resolution = Theory_document.read_resolution reader in
  Image_codec.skip_rest reader;
  Image_codec.finish reader;
  if Theory_document.resolution_holds ~linked resolution then
    Some (Theory_document.installed_resolved resolution document ~initial:view theory)
  else None

(* With GRADED_VALIDATE_EXPORT set, every theory installed whole, and every
   theory checked from source whose imports were, is also joined as an
   importer that installs none of its imports would join it: its imports'
   own declarations read from their images, each over such a join of its
   own imports ({!Theory.export_join}), where the image reads alike, and
   otherwise the theory installed. The join must hold what {!Theory.export_view}
   of the theory's real join holds, the import join of those imports what
   the real join holds, and the theory read over it what the theory
   declares itself, or the load fails. Every theory is installed over its
   real join meanwhile, which these are compared with. *)
module Export_validation = struct
  let enabled () = match Sys.getenv_opt "GRADED_VALIDATE_EXPORT" with Some "" | None -> false | Some _ -> true

  (* What each theory stands for in such a join, by its name and its
     signature: the loader may give an importer the theory again with its
     documentation linked, and another load a theory of the same name. *)
  let handles : (string, Kernel.signature * Theory.t) Hashtbl.t = Hashtbl.create 256
  let lock = Mutex.create ()
  let validated = Atomic.make 0 and skipped = Atomic.make 0

  let key theory = Theory_name.to_string (Theory.name theory)
  let handle theory = Mutex.protect lock (fun () ->
      match Hashtbl.find_opt handles (key theory) with
      | Some (signature, handle) when signature == Theory.signature theory -> Some handle
      | Some _ | None -> None)
  let remember theory handle =
    Mutex.protect lock (fun () -> Hashtbl.replace handles (key theory) (Theory.signature theory, handle))

  let differ name what =
    Internal_error.violated ("the join of " ^ Theory_name.to_string name ^ " without installing its imports differs from \
                              its import join in its " ^ what)

  (* The join of the theory's imports made from their handles, checked
     against its real join, or [None] where some import has none. *)
  let view ~base ~imports (initial : Theory.t) =
    let handles = List.map handle imports in
    if List.exists Option.is_none handles then (Atomic.incr skipped; None) else
    let name = Theory.name initial in
    let handles = List.map Option.get handles in
    let made = Theory.export_join ~name base handles in
    (match Theory.view_alike made (Theory.export_view initial) with
     | Ok () -> () | Error what -> differ name what);
    (* What an importer installing none of its imports joins of them. *)
    (match Theory.join_alike (Theory.import ~name base handles) initial with
     | Ok () -> () | Error what -> differ name ("import join's " ^ what));
    Atomic.incr validated;
    Some made

  (* The handle of a theory installed whole from [contents]: its own
     declarations read over [view] where its image reads alike, checked
     against the theory installed, and otherwise the theory itself. *)
  let installed ~imported_theory ~exportable (document : Theory_syntax.t) view (checked : Theory_document.checked) contents =
    let theory = checked.theory in
    match view with
    | Some view when exportable ->
        (* Read in the theory's own signature, so that what it reads is
           compared with the theory's declarations structurally. *)
        let kernel, payload = Image_codec.kernel contents in
        let reader = Image_codec.reader ~authority:(authority ()) ~source:document.source ~imported_theory kernel
            [|Theory.signature theory|] payload in
        let read = Theory.read_image reader view in
        (match Theory.exported_alike theory ~view read with
         | Ok () -> () | Error what -> differ (Theory.name theory) ("own " ^ what));
        (* Its documentation as recorded is as it was resolved again. *)
        let recorded = Theory_document.installed_resolved (Theory_document.read_resolution reader) document ~initial:view read in
        let entity = Documentation.theory_entity (Theory.name theory) in
        if not (Option.equal Documentation.equal (Theory.documentation recorded.theory entity) (Theory.documentation theory entity)
                && List.equal Diagnostic.equal recorded.warnings checked.warnings) then
          differ (Theory.name theory) "own documentation as recorded";
        Option.iter (fun what -> differ (Theory.name theory) ("own " ^ what))
          (Environment.whole_difference (Theory.environment theory) (Theory.environment read));
        remember theory read
    | Some _ | None -> remember theory theory

  let () = if enabled () then at_exit (fun () ->
      Printf.eprintf "export validation: %d joins validated, %d without every import's handle\n%!"
        (Atomic.get validated) (Atomic.get skipped))
end

let export_validations () = Atomic.get Export_validation.validated, Atomic.get Export_validation.skipped

(* Look up checked sources in the exact transitive import closure that the
   image key binds, walked only as far as each lookup needs. *)
let imported_sources project (input : L.verification_input) =
  L.closure_lookup project (List.map (fun (_, _, identity) -> identity) input.verification_imports)

(* The record of a checked theory, or why it has none: the theory, then what
   its pages show of each command. *)
(* Whether the theory's own declarations, read from [contents] over
   {!Theory.export_view} of the join it was checked from, in its own
   signature, are those it declares. Any failure to read them so is a
   difference. *)
let reads_alike ?imported_theory (checked : Theory_document.checked) contents =
  match
    let kernel, payload = Image_codec.kernel contents in
    let reader = Image_codec.reader ~authority:(authority ()) ~source:checked.document.source ?imported_theory kernel
        [|Theory.signature checked.theory|] payload in
    let view = Theory.export_view checked.initial in
    Theory.exported_alike checked.theory ~view (Theory.read_image reader view)
  with
  | Ok () -> Ok ()
  | Error what -> Error what
  | exception (Image_codec.Malformed reason | Refusal.Refused {reason; _}) -> Error reason

let exportable (checked : Theory_document.checked) =
  match
    let writer = Image_codec.writer ~source:checked.document.source () in
    Theory.write_image writer checked.theory;
    Image_codec.contents writer ~origin:(Theory.signature checked.initial) (Theory.signature checked.theory)
  with
  | contents -> reads_alike checked contents
  | exception (Image_codec.Unsupported reason | Refusal.Refused {reason; _}) -> Error reason

let record store ~imported (checked : Theory_document.checked) =
  match
    let writer = Image_codec.writer ~source:checked.document.source ~imported () in
    Theory.write_image writer checked.theory;
    Theory_document.write_resolution writer (Theory_document.header_resolution checked.document checked.theory);
    Theory_document.write_presentation writer checked;
    Image_codec.contents writer ~origin:(Theory.signature checked.initial) (Theory.signature checked.theory)
  with
  | contents -> Whole {frontend = store.frontend; contents}
  | exception Image_codec.Unsupported reason -> Fallback reason
  | exception (Refusal.Refused {reason; _} | Invalid_argument reason) -> Fallback ("recording it failed: " ^ reason)

(* The occurrences an obligation's proof reported, as bytes of their own:
   its types are read in the signature of the lexical theory that proves
   it, whichever theory has the obligation's image. *)
let write_occurrences ~source ~imported signature occurrences =
  let writer = Image_codec.writer ~source ~imported () in
  Theory_document.write_proof_occurrences writer occurrences;
  Image_codec.contents writer ~origin:signature signature

let read_occurrences ~source ~imported_theory signature bytes =
  let kernel, payload = Image_codec.kernel bytes in
  let stages = Kernel.Image.stages (authority ()) signature (Image_codec.decoded kernel) in
  let reader = Image_codec.reader ~authority:(authority ()) ~source ~imported_theory kernel stages payload in
  let occurrences = Theory_document.read_proof_occurrences reader in
  Image_codec.finish reader;
  occurrences

(* A theory whose theorems an image provided: one more for its builder, if
   a builder signed it. *)
let trusted_use store = function
  | Built -> ()
  | Signed {builder; public_key; fingerprint} ->
      Mutex.protect store.lock (fun () ->
          let used = builder, public_key, fingerprint in
          Hashtbl.replace store.trusted used (1 + Option.value ~default:0 (Hashtbl.find_opt store.trusted used)))

let compared store theory origin difference =
  Mutex.protect store.lock (fun () ->
      store.comparisons <- {compared_theory = theory; compared_origin = origin; difference} :: store.comparisons)

(* Under no lock: remember whether the image at [key] reads alike over its
   export view. *)
let measured store key exact =
  Mutex.protect store.lock (fun () ->
      if Hashtbl.length store.exact >= store.limits.max_files then Hashtbl.reset store.exact;
      Hashtbl.replace store.exact key exact)

(* Under no lock: remember the interface digest of the theory whose image
   is at [key], taken of its check by a measuring session, so that a pack
   records one for every member, importers or none. A theory installed from
   a pack member is named by the digest the member records ([offered]), as
   its importers name it: one installed over its header alone has no
   commands to take it of. *)
let measured_interface ?offered store (input : L.verification_input) key (checked : Theory_document.checked) =
  let known = match offered with
    | Some _ -> offered
    | None -> Mutex.protect store.lock (fun () ->
        match Hashtbl.find_opt store.interfaces key with
        | Some _ as taken -> taken
        | None -> Hashtbl.find_opt store.measured_interfaces key) in
  let taken = match known with
    | Some taken -> taken
    | None ->
        let lookup = imported_sources (fun _ source -> Source.identity source) input in
        Theory_interface.digest ~imported:(fun source -> Option.map fst (lookup (Source.identity source))) checked in
  Mutex.protect store.lock (fun () ->
      if Hashtbl.length store.measured_interfaces >= store.limits.max_files then Hashtbl.reset store.measured_interfaces;
      Hashtbl.replace store.measured_interfaces key taken)

let verifier ?(whole = fun _ -> true) ?(results = false) ?(exactness = false) store (input : L.verification_input) =
  if store.read && Kernel.Image.disabled () then None else (
    change store (fun counts -> {counts with theories = counts.theories + 1});
    let document = input.verification_document in
    let name = Theory_name.to_string document.name in
    match key store input with
    | None | (exception Invalid_argument _) ->
        change store (fun counts -> {counts with declined = counts.declined + 1}); None
    | Some (key, source_digest, pointer) ->
        Mutex.protect store.lock (fun () ->
            if Hashtbl.length store.sessions >= store.limits.max_files then Hashtbl.reset store.sessions;
            Hashtbl.replace store.sessions key
              {session_theory = name; session_source = source_digest;
               session_imports = List.map (fun (import, _, _) -> Theory_name.to_string import) input.verification_imports});
        let started = now () in
        let exact_frontend = function
          | Whole {frontend; _} -> String.equal frontend store.frontend
          | Fallback _ -> false in
        let fits_slot slot whole =
          match slot with
          | Portable _ -> true
          | Variant _ -> exact_frontend whole in
        (* The interface digest the pack recorded of each member read, by
           slot, if the pack is of this front end, which took it, and
           whether its image reads alike over its export view. *)
        let member_interfaces = ref [] and member_exact = ref [] and member_measured = ref [] in
        (* The member of a pack standing for the image at [slot], admitted as
           that image would be; one refused leaves the loose image to read. *)
        let read_member slot =
          Option.bind (packed store slot) (fun (pack, rank) ->
              let rejected reason = reject_member store pack rank ~name reason; None in
              match member_payload pack rank ~key ~name with
              | exception (Refusal.Refused {reason; _} | Image_codec.Malformed reason | Invalid_argument reason) -> rejected reason
              | bytes, (table, kernel, whole), origin ->
                  match decoded table kernel whole origin with
                  | exception (Refusal.Refused {reason; _} | Image_codec.Malformed reason) -> rejected reason
                  | image when not (vouched store image.origin) -> rejected "a builder this machine does not trust signed it"
                  | image when not (fits_slot slot image.whole) -> rejected "the variant does not contain a matching whole record"
                  | image ->
                      used_pack store pack;
                      if String.equal (Pack.header pack).frontend store.frontend then (
                        member_interfaces := (slot, Pack.interface pack rank) :: !member_interfaces;
                        member_measured := (slot, Pack.measured pack rank) :: !member_measured;
                        member_exact := (slot, Pack.exportable pack rank) :: !member_exact);
                      (* As for a loose image, its proofs' timings are read
                         only if a proof is taken from it. *)
                      let timings = lazy (snd (parse_timings
                          (try Pack.timings pack rank with Refusal.Refused _ | Invalid_argument _ -> ""))) in
                      Some (Ok (Some ((image, timings), Bytes.length bytes - secret_length)))) in
        let read_record slot =
          let unusable reason =
            change store (fun counts -> {counts with unusable = counts.unusable + 1});
            refuse store name reason;
            Error () in
          match read_member slot with
          | Some found -> found
          | None ->
          match read_bytes store slot with
          | Missing -> Ok None
          | Previously_refused -> Error ()
          | Read (bytes, stat) ->
              let invalid reason = remember_refusal store slot stat; unusable reason in
              let fits_slot = fits_slot slot in
              (match decode ~secret:store.secret ~key ~name bytes with
               | image ->
                   if not (vouched store image.origin) then invalid "a builder this machine does not trust signed it"
                   else if fits_slot image.whole then (
                     touch store slot stat;
                     (* Its proofs' timings are read only if a proof is
                        taken from it: a theory installed whole takes none. *)
                     let timings = lazy (snd (read_timings (timings_path store slot))) in
                     Ok (Some ((image, timings), Bytes.length bytes - secret_length)))
                   else invalid "the variant does not contain a matching whole record"
               | exception (Refusal.Refused {reason; _} | Image_codec.Malformed reason) ->
                   invalid reason)
          | exception (Refusal.Refused {reason; _} | Sys_error reason) -> unusable reason
          | exception Unix.Unix_error (error, operation, _) ->
              unusable (operation ^ ": " ^ Unix.error_message error) in
        let portable_slot = Portable key and variant = frontend_slot store key in
        (* A portable record from another front end is rewritten in this
           front end's slot. *)
        let rewritten whole = match whole with
          | Whole _ when not (exact_frontend whole) -> variant
          | Whole _ | Fallback _ -> portable_slot in
        let read_slot = ref None in
        (* Whether the image was found by the theory's proof pointer, at
           another key, and offers only its obligations. *)
        let pointed = ref false in
        let found, timings, write_slot =
          if not store.read then None, Lazy.from_val (Hashtbl.create 1), portable_slot
          else
            let portable ~variant_missing =
              match read_record portable_slot with
              | Ok (Some ((image, _), _) as hit) -> read_slot := Some portable_slot; hit, rewritten image.whole
              | Ok None ->
                  if variant_missing then change store (fun counts -> {counts with misses = counts.misses + 1});
                  None, portable_slot
              | Error () -> None, portable_slot in
            let chosen, slot = match read_record variant with
              | Ok (Some _ as hit) -> read_slot := Some variant; hit, variant
              | Ok None -> portable ~variant_missing:true
              | Error () -> portable ~variant_missing:false in
            match chosen with
            | Some ((image, timings), bytes) ->
                change store (fun counts -> {counts with hits = counts.hits + 1;
                                                         bytes_read = counts.bytes_read + bytes});
                Some image, timings, slot
            | None ->
                (* An image this store lacks may be in a shared store, signed
                   by a builder this machine trusts. *)
                let shared slot =
                  Option.bind (shared_image store ~key ~name slot) (fun found ->
                      let (payload, (_, _, whole), _) = found in
                      if slot = variant && not (exact_frontend whole) then (
                        refuse store name "the shared variant does not contain a matching whole record"; None)
                      else match copy_shared store ~name slot found with
                      | image ->
                          change store (fun counts -> {counts with copied = counts.copied + 1;
                                                                   bytes_read = counts.bytes_read + String.length payload});
                          Some (image, if slot = variant then variant else rewritten image.whole)
                      | exception (Refusal.Refused {reason; _} | Image_codec.Malformed reason) -> refuse store name reason; None) in
                match (if store.shared = [] then None else
                         match shared variant with
                         | Some _ as found -> found
                         | None -> shared portable_slot) with
                | Some (image, slot) -> Some image, Lazy.from_val (Hashtbl.create 1), slot
                | None ->
                    match pointed_image store ~pointer ~key ~name with
                    | Some (image, read_at, bytes) ->
                        pointed := true;
                        change store (fun counts -> {counts with pointed = counts.pointed + 1;
                                                                 bytes_read = counts.bytes_read + bytes});
                        (* Its record was made over other imports, and is
                           never installed. *)
                        Some {image with whole = Fallback "its imports changed since its image was written"},
                        lazy (snd (read_timings (timings_path store read_at))), portable_slot
                    | None -> None, Lazy.from_val (Hashtbl.create 1), slot in
        (* Proofs taken from the image may be taken on several domains. *)
        let timings_lock = Mutex.create () in
        let timings () = Mutex.protect timings_lock (fun () -> Lazy.force timings) in
        (* The signed image a fresh check is compared with. *)
        let signed = if not store.compare then None else
            match signed_payload store ~key ~name variant with
            | Some _ as found -> found
            | None -> signed_payload store ~key ~name portable_slot in
        (* Every obligation's theorem, as the check proved it or took it from
           the image, by command offset and ordinal. *)
        let proved = Hashtbl.create 64 and proved_lock = Mutex.create () in
        let accepted = Atomic.make 0 and refused = Atomic.make 0 and missing = Atomic.make 0 in
        let failed_install = Atomic.make false in
        (* A whole record stands in for elaborating the source, which only
           the front end that wrote it would elaborate to the same theory. *)
        let superseded = match found with
          | Some {whole = Whole _ as whole; _} -> not (exact_frontend whole)
          | Some {whole = Fallback _; _} | None -> false in
        let imported_theory = lazy (let by_theory = imported_sources (fun name _ -> name) input in
                                    Theory_interface.anchored_theories (fun name -> Option.map snd (by_theory name))) in
        let image = Option.map (fun {table; kernel; _} ->
            {Theory_document.image_theorem = (fun (command : Theory_syntax.command) ordinal signature ->
                 match Hashtbl.find_opt table (command.range.start, ordinal) with
                 | None -> Atomic.incr missing; None
                 | Some {index; occurrences; methods} -> (
                     match
                       let theorem = Kernel.Image.theorem (authority ()) signature kernel index in
                       theorem, read_occurrences ~source:document.source ~imported_theory:(Lazy.force imported_theory) signature occurrences
                     with
                     | theorem, reported ->
                         let milliseconds = Option.value ~default:0 (Hashtbl.find_opt (timings ()) (command.range.start, ordinal)) in
                         Some {Theory_document.stored_theorem = theorem; stored_occurrences = reported; stored_methods = methods;
                               stored_seconds = float_of_int milliseconds /. 1000.}
                     | exception (Refusal.Refused {reason; _} | Image_codec.Malformed reason) ->
                         Atomic.incr refused; refuse store name reason; None));
             image_outcome = (fun _ _ certified ->
                 if certified then Atomic.incr accepted
                 else (Atomic.incr refused; refuse store name "a stored theorem does not certify its obligation"))}) found in
        (* What the pack the image was read from records of its interface.
           A session recording results reads them from the whole document,
           which the loader gives it only when no interface is offered. *)
        let interface = match !read_slot with
          | Some slot when not results -> Option.join (List.assoc_opt slot !member_interfaces)
          | Some _ | None -> None in
        (* Only a pack member is read over its export view, as the pack
           records it may be. Measuring images, and validating the joins,
           install over the import join, which they are compared with. *)
        let exportable = match found, !read_slot with
          | Some {whole = Whole _; _}, Some slot ->
              List.assoc_opt slot !member_exact = Some true && whole document.name && not superseded && not results
              && not exactness && not (Export_validation.enabled ())
          | Some {whole = Whole _ | Fallback _; _}, _ | None, _ -> false in
        Some {L.image; interface; exportable;
              install_exported = (fun ~linked (document : Theory_syntax.t) view ->
                  match found with
                  | Some {whole = Whole {contents; _}; origin; _} when exportable -> (
                      match install_exported ~imported_theory:(Lazy.force imported_theory) ~linked document contents view with
                      | Some checked ->
                          let elapsed = now () -. started in
                          change store (fun counts -> {counts with installed = counts.installed + 1;
                                                                   install_seconds = counts.install_seconds +. elapsed});
                          trusted_use store origin;
                          record_seconds store name elapsed;
                          Some checked
                      | None -> None
                      (* Installed over the import join instead, which
                         reports how the image fails. *)
                      | exception (Refusal.Refused _ | Invalid_argument _ | Image_codec.Malformed _) -> None)
                  | Some {whole = Whole _ | Fallback _; _} | None -> None);
              observe_proved = (fun (obligation : Theory_document.proved_obligation) ->
                  Mutex.protect proved_lock (fun () ->
                      Hashtbl.replace proved (obligation.command.range.start, obligation.ordinal)
                        (obligation.certificate, obligation.proof_occurrences, Theory.signature obligation.language,
                         obligation.proof_methods, milliseconds obligation.proof_seconds)));
              install = (fun (document : Theory_syntax.t) initial ->
                  match found with
                  | Some {whole = Whole {contents; _}; origin; _} when whole document.name && not superseded -> (
                      let imported_theory = Lazy.force imported_theory in
                      match install ~imported_theory ~results document contents initial with
                      | checked ->
                          let exact = lazy (Result.is_ok (reads_alike ~imported_theory checked contents)) in
                          if exactness then begin
                            measured store key (Lazy.force exact);
                            let offered = match interface, !read_slot with
                              | Some _, _ -> interface
                              | None, Some slot -> Option.map Option.some (Option.join (List.assoc_opt slot !member_measured))
                              | None, None -> None in
                            measured_interface ?offered store input key checked
                          end;
                          if Export_validation.enabled () then
                            Export_validation.installed ~imported_theory ~exportable:(Lazy.force exact) document
                              (Export_validation.view ~base:(fst input.verification_base)
                                 ~imports:(List.map (fun (_, theory, _) -> theory) input.verification_imports) initial)
                              checked contents;
                          let elapsed = now () -. started in
                          change store (fun counts -> {counts with installed = counts.installed + 1;
                                                                   install_seconds = counts.install_seconds +. elapsed});
                          trusted_use store origin;
                          record_seconds store name elapsed;
                          Some checked
                      | exception exn when not (Control_exception.is_control exn) ->
                          Atomic.set failed_install true;
                          change store (fun counts -> {counts with install_failures = counts.install_failures + 1});
                          refuse store name ("installing its image: " ^ (match exn with
                              | Refusal.Refused {reason; _} | Invalid_argument reason | Image_codec.Malformed reason -> reason
                              | exn -> Printexc.to_string exn));
                          None)
                  | Some {whole = Whole _; _} when superseded && whole document.name ->
                      fallback store "another build of the front end recorded it"; None
                  | Some {whole = Fallback reason; _} -> fallback store reason; None
                  | Some {whole = Whole _; _} | None -> None);
              complete_theory = (fun (checked : Theory_document.checked) ->
                  (* A measuring session takes the interface digest of every
                     theory it checks, the root of its load included. *)
                  if exactness then measured_interface store input key checked;
                  if Export_validation.enabled () then begin
                    ignore (Export_validation.view ~base:(fst input.verification_base)
                              ~imports:(List.map (fun (_, theory, _) -> theory) input.verification_imports) checked.initial);
                    Export_validation.remember checked.theory checked.theory
                  end;
                  let elapsed = now () -. started in
                  let accepted = Atomic.get accepted and refused = Atomic.get refused and missing = Atomic.get missing in
                  (* A theory loads from its image when the image discharged
                     every proof, or it read the image at its key and has no
                     proof to run; an image its pointer offered, made over
                     other imports, stands for nothing a theory with no proof
                     reads. A requested root always runs its proofs, even
                     when its image was read, and so counts as checked from
                     source. *)
                  let unproved = Mutex.protect proved_lock (fun () -> Hashtbl.length proved = 0) in
                  let whole_proofs = refused = 0 && missing = 0
                                     && (not checked.source_checked || (Option.is_some found && not !pointed && unproved)) in
                  change store (fun counts ->
                      let counts = {counts with accepted = counts.accepted + accepted; refused = counts.refused + refused;
                                                missing = counts.missing + missing} in
                      if whole_proofs then {counts with from_image = counts.from_image + 1; image_seconds = counts.image_seconds +. elapsed}
                      else if accepted > 0 then {counts with partial = counts.partial + 1; source_seconds = counts.source_seconds +. elapsed}
                      else {counts with from_source = counts.from_source + 1; source_seconds = counts.source_seconds +. elapsed});
                  record_seconds store name elapsed;
                  (* Theorems a builder vouched for keep its name: on what
                     this check provides of them, and on the image written
                     again with them. *)
                  let origin = match found with
                    | Some {origin = Signed _ as origin; _} when accepted > 0 -> trusted_use store origin; origin
                    | Some {origin = Signed _ | Built; _} | None -> Built in
                  (* An image every offered theorem of which was usable, and
                     whose record this front end can install, is already
                     current; any other is written again. *)
                  if Option.is_none found || !pointed || refused > 0 || missing > 0 || Atomic.get failed_install || superseded then (
                    (* What the image needs, taken now: the encoding may
                       outlive this session, whose proved obligations
                       [close_verification] forgets. *)
                    let by_snapshot = imported_sources (fun _ source -> Source.identity source) input in
                    let imported = Theory_interface.anchored_sources (fun source -> Option.map fst (by_snapshot (Source.identity source))) in
                    let first = Option.is_none found in
                    let proved = Mutex.protect proved_lock (fun () ->
                        Hashtbl.fold (fun position proof found -> (position, proof) :: found) proved []) in
                    (* A store that reads no image measures each as it writes it. *)
                    let imported_theory = if exactness && not store.read then Some (Lazy.force imported_theory) else None in
                    submit store ~control:input.verification_control ~name (fun () ->
                        let whole = record store ~imported checked in
                        (match whole, imported_theory with
                         | Whole {contents; _}, Some imported_theory ->
                             measured store key (Result.is_ok (reads_alike ~imported_theory checked contents))
                         | (Whole _ | Fallback _), _ -> ());
                        (match whole with Fallback reason when first -> fallback store reason | Fallback _ | Whole _ -> ());
                        if write_slot = variant && not (exact_frontend whole) then None else
                        let signature = Theory.signature checked.theory in
                        let obligations =
                          List.filter (fun (_, (theorem, _, _, _, _)) -> Kernel.Signature.admits signature theorem) proved
                          |> List.sort (fun (left, _) (right, _) -> compare left right) in
                        let source = checked.document.source in
                        let positions = List.map (fun ((offset, ordinal), (_, occurrences, language, methods, _)) ->
                            offset, ordinal, write_occurrences ~source ~imported language occurrences, methods) obligations in
                        let timings = encode_timings (List.map (fun ((offset, ordinal), (_, _, _, _, milliseconds)) ->
                            offset, ordinal, milliseconds) obligations) in
                        match
                          let payload = payload ~key ~name positions
                              (Kernel.Image.encode signature (List.map (fun (_, (theorem, _, _, _, _)) -> theorem) obligations)) whole in
                          Option.iter (fun (signed, signed_origin) ->
                              compared store name signed_origin
                                (compare_images ~key ~name ~fresh:(Buffer.contents payload) ~signed)) signed;
                          seal_image ~secret:store.secret ~origin payload
                        with
                        | bytes when String.length bytes <= store.limits.max_bytes ->
                            (* The key binds the exact source checked, so the image is
                               written at once, whether or not the loader goes on to
                               publish this check: a load cancelled or superseded
                               later still keeps every image it has earned. *)
                            Some {job_location = write_slot; job_name = name; bytes; timings; job_pointer = Some pointer}
                        | _ ->
                            change store (fun counts -> {counts with write_failures = counts.write_failures + 1});
                            None
                        | exception (Refusal.Refused {reason; _} | Invalid_argument reason) ->
                            change store (fun counts -> {counts with write_failures = counts.write_failures + 1});
                            refuse store name ("encoding its image: " ^ reason);
                            None)));
              close_verification = (fun () -> Mutex.protect proved_lock (fun () -> Hashtbl.reset proved))})

let reads store = store.read

let usage store = Mutex.protect store.lock (fun () ->
    {store.counts with encoding = Queue.length store.deferred + store.deferring; queued = Queue.length store.jobs;
                       queued_bytes = store.queued_bytes})
let refusals store = Mutex.protect store.lock (fun () -> store.recent)

type builder_use = { builder : string; public_key : string; fingerprint : string; theories : int }

let trusted store =
  Mutex.protect store.lock (fun () ->
      Hashtbl.fold (fun (builder, public_key, fingerprint) theories uses -> {builder; public_key; fingerprint; theories} :: uses)
        store.trusted [])
  |> List.sort compare

type difference = { differing : string; signer : string; signer_fingerprint : string; reason : string }

let comparisons store =
  let comparisons = Mutex.protect store.lock (fun () -> store.comparisons) in
  List.length comparisons,
  List.rev (List.filter_map (fun comparison ->
      match comparison.difference, comparison.compared_origin with
      | Some reason, Signed {builder; fingerprint; _} ->
          Some {differing = comparison.compared_theory; signer = builder; signer_fingerprint = fingerprint; reason}
      | Some reason, Built -> Some {differing = comparison.compared_theory; signer = ""; signer_fingerprint = ""; reason}
      | None, (Built | Signed _) -> None) comparisons)

let shared_stores store = List.map (fun shared -> shared.shared_directory) store.shared

let shared_store directory = ignore (open_shared directory)

let compares store = store.compare

(* {2 Publishing into a shared store} *)

type publication = { published : int; unchanged : int; foreign : int; index : string option }

(* A file of a shared store, readable by everyone and installed by atomic
   rename, so that a reader sees the whole of it or none. *)
let write_shared target text =
  let temporary = Printf.sprintf "%s.%d-%d.partial" target (Unix.getpid ()) (Domain.self () :> int) in
  match with_descriptor temporary [Unix.O_WRONLY; O_CREAT; O_TRUNC; O_CLOEXEC] 0o644 (fun descriptor ->
      let rec drain offset =
        if offset < String.length text then
          drain (offset + Unix.write_substring descriptor text offset (String.length text - offset)) in
      drain 0) with
  | () -> Unix.rename temporary target
  | exception error -> (try Unix.unlink temporary with Unix.Unix_error _ -> ()); raise error

let prepare_shared destination =
  Graded_core.File.make_directory destination;
  let marker = Filename.concat destination shared_marker in
  (match In_channel.with_open_bin marker In_channel.input_all with
   | text when String.equal text shared_format -> ()
   | _ -> Refusal.refuse (destination ^ " is a shared image store of another format")
   | exception Sys_error _ -> write_shared marker shared_format);
  Graded_core.File.make_directory (Filename.concat destination index_directory)

let publish_as ~prover store ~signing_key ~destination =
  drain store;
  let destination = absolute destination in
  prepare_shared destination;
  let sessions = List.sort compare (Mutex.protect store.lock (fun () ->
      Hashtbl.fold (fun key session sessions -> (key, session.session_theory) :: sessions) store.sessions [])) in
  let lines = ref [] and published = ref 0 and unchanged = ref 0 and foreign = ref 0 in
  List.iter (fun (key, name) ->
      List.iter (fun slot ->
          match stored_payload store ~key ~name slot with
          | None -> ()
          | Some (_, Signed _) -> incr foreign
          | Some (payload, Built) ->
                  let file = filename slot in
                  let target = Filename.concat destination file in
                  let digest = Digest.BLAKE256.string payload in
                  (match Digest.BLAKE256.file target with
                   | current when String.equal current digest -> incr unchanged
                   | _ -> write_shared target payload; incr published
                   | exception Sys_error _ -> write_shared target payload; incr published);
                  lines := Printf.sprintf "image %s %s %s\n" file (Digest.BLAKE256.to_hex digest) name :: !lines)
        [Portable key; frontend_slot store key]) sessions;
  let index = if !lines = [] then None else (
      let message = String.concat "" ((index_header ^ "\n") :: ("prover " ^ prover ^ "\n") :: List.sort compare !lines) in
      let signature = Builder_signature.sign ~key_file:signing_key message in
      let target = List.fold_left Filename.concat destination
          [index_directory; Digest.BLAKE256.to_hex (Digest.BLAKE256.string message) ^ index_suffix] in
      write_shared target (message ^ signature);
      Some target) in
  {published = !published; unchanged = !unchanged; foreign = !foreign; index}

let publish store ~signing_key ~destination = publish_as ~prover:Trusted_identity.digest store ~signing_key ~destination

(* {2 Building a pack} *)

type packing = { pack_file : string option; pack_identity : string option; pack_members : int; packed_theories : string list;
                 unpacked : string list; foreign_theories : string list; unmeasured : string list;
                 library_interface : Pack.library_interface option; uninterfaced : string list }

(* The members of a pack of the theories [member] selects that this store
   has sessions of, or the theories it lacks an image of, or, with
   [own_only], those of which it holds only images another builder signed. *)
let build_pack store ~library ~member ~own_only write =
  drain store;
  let sessions = List.sort compare (Mutex.protect store.lock (fun () ->
      Hashtbl.fold (fun key session sessions ->
          if member session.session_theory then (key, session.session_theory, session) :: sessions else sessions)
        store.sessions [])) in
  (* The images this store would read of each theory, which must still be
     vouched for: no theory is packed from an image it would refuse. *)
  let found = List.map (fun (key, name, session) ->
      key, name, session, List.filter_map (fun slot ->
          match stored_payload store ~key ~name slot with
          | Some (_, origin) when vouched store origin -> Some (slot, origin)
          | Some _ | None -> None) [Portable key; frontend_slot store key]) sessions in
  let names select = List.sort_uniq String.compare (List.filter_map (fun (_, name, _, slots) ->
      if select slots then Some name else None) found) in
  let signed = List.exists (fun (_, origin) -> origin <> Built) in
  let missing = names (fun slots -> slots = []) and packed = names (fun slots -> slots <> []) in
  let foreign = if own_only then names signed else [] in
  if missing <> [] || foreign <> [] then
    {pack_file = None; pack_identity = None; pack_members = 0; packed_theories = packed; unpacked = missing; foreign_theories = foreign;
     unmeasured = []; library_interface = None; uninterfaced = []}
  else
    let exact key = Mutex.protect store.lock (fun () -> Hashtbl.find_opt store.exact key) in
    let unmeasured = List.sort_uniq String.compare (List.filter_map (fun (key, name, _, _) ->
        if Option.is_none (exact key) then Some name else None) found) in
    let members = List.concat_map (fun (key, name, session, slots) ->
        let interface, measured = Mutex.protect store.lock (fun () ->
            Hashtbl.find_opt store.interfaces key, Option.join (Hashtbl.find_opt store.measured_interfaces key)) in
        let exportable = exact key = Some true in
        List.map (fun (slot, origin) ->
            {Pack.name; file = filename slot; imports = session.session_imports; source_digest = session.session_source;
             interface; measured; exportable; origin; timings = stored_timings store slot;
             payload = (fun () -> match stored_payload store ~key ~name slot with
                 | Some (payload, _) -> payload
                 | None -> Refusal.refuse ("the image of " ^ name ^ " could not be read again while the pack was written"))})
          slots) found in
    let uninterfaced = List.sort_uniq String.compare (List.filter_map (fun (member : Pack.member) ->
        match member.measured with Some _ -> None | None -> Some member.name) members) in
    let written = write members in
    let identity = Filename.chop_suffix (Filename.basename written) Pack.suffix in
    {pack_file = Some written; pack_identity = Some identity; pack_members = List.length members; packed_theories = packed;
     unpacked = []; foreign_theories = []; unmeasured; library_interface = Pack.members_interface ~library members; uninterfaced}

let unmeasured store ~member =
  drain store;
  Mutex.protect store.lock (fun () ->
      Hashtbl.fold (fun key session names ->
          if member session.session_theory && not (Hashtbl.mem store.exact key) then session.session_theory :: names else names)
        store.sessions [])
  |> List.sort_uniq String.compare

let pack_header store ~prover ~library ~library_digest =
  {Pack.image_format = file_format; kernel_format = Kernel.Image.format; trusted = prover; frontend = store.frontend;
   library; library_digest}

let pack store ~library ~library_digest ~member =
  build_pack store ~library ~member ~own_only:false (fun members ->
      let header = pack_header store ~prover:Trusted_identity.digest ~library ~library_digest in
      let written = Pack.write ~secret:store.secret ~directory:(make_pack_directory store) header members in
      (* The pack is read at the next lookup, in this process too. *)
      Mutex.protect store.packs.pack_lock (fun () -> store.packs.pack_scanned <- neg_infinity; store.packs.listing <- None);
      written)

let publish_pack_as ~prover store ~library ~library_digest ~member ~signing_key ~destination =
  build_pack store ~library ~member ~own_only:true (fun members ->
      let destination = absolute destination in
      prepare_shared destination;
      let directory = Filename.concat destination pack_store_directory in
      Graded_core.File.make_directory directory;
      let header = pack_header store ~prover ~library ~library_digest in
      Pack.publish ~sign:(Builder_signature.sign ~namespace:Builder_signature.pack_namespace ~key_file:signing_key) ~directory header
        (List.map (fun (member : Pack.member) -> {member with timings = ""}) members))

let publish_pack store ~library ~library_digest ~member ~signing_key ~destination =
  publish_pack_as ~prover:Trusted_identity.digest store ~library ~library_digest ~member ~signing_key ~destination

type pack_use = { library : string; identity : string; path : string; members_read : int; signed_by : string option;
                  interface : Pack.library_interface option }

let packs_used store =
  Mutex.protect store.packs.pack_lock (fun () ->
      Hashtbl.fold (fun identity (pack, read) uses ->
          let library = try (Pack.header pack).library with Refusal.Refused _ -> "" in
          let signed_by = match Pack.copied pack with Some (Signed {builder; _}) -> Some builder | Some Built | None -> None in
          let interface = try Pack.interface_of pack with Refusal.Refused _ -> None in
          {library; identity; path = Pack.path pack; members_read = read; signed_by; interface} :: uses) store.packs.uses [])
  |> List.sort compare

(* {2:remote Remote caches}

   A remote cache ({!Remote_cache}) holds published packs, as a shared
   store's [packs] directory does, and a key entry for each: a small file
   at [keys/KEY] naming the identity of the pack published for exactly the
   inputs the key digests. Over HTTP nothing can be listed, so a reader
   asks only for what a key names. It verifies a fetched pack as it
   verifies one copied from a shared store, and in addition that it is of
   the library and sources it was fetched for; then it copies it into this
   store, under this user's seal, naming its builder. *)

let remote_key_format = "graded-remote-cache-key 1"
let key_entry_header = "graded-remote-key 1"
let largest_key_entry = 4096

let remote_key store ~build ~library ~library_digest ~requirements =
  let requirements = List.sort_uniq compare requirements in
  Digest.BLAKE256.to_hex
    (digest ([remote_key_format; string_of_int file_format; string_of_int Kernel.Image.format; string_of_int Pack.format;
              Trusted_identity.digest; store.frontend; build; library; library_digest; string_of_int (List.length requirements)]
             @ List.concat_map (fun (name, digest) -> [name; digest]) requirements))

let key_entry identity = Printf.sprintf "%s\npack %s\n" key_entry_header identity

let hexadecimal text =
  String.length text = 2 * digest_length && String.for_all (function '0' .. '9' | 'a' .. 'f' -> true | _ -> false) text

let parse_key_entry text =
  match String.split_on_char '\n' text with
  | [header; line; ""] when String.equal header key_entry_header ->
      (match String.split_on_char ' ' line with
       | ["pack"; identity] when hexadecimal identity -> Some identity
       | _ -> None)
  | _ -> None

(* A segment this store holds already: a private regular file of its name
   and length, whose bytes each member read is checked against. *)
let holds_segment directory (file, _, length) =
  match Unix.lstat (Filename.concat directory file) with
  | stat -> regular stat && stat.st_perm land 0o077 = 0 && stat.st_size = length
  | exception Unix.Unix_error _ -> false

let unix_reason error = String.uncapitalize_ascii (Unix.error_message error)

(* The outcome of a step: go on with its value, or stop with an outcome.
   What is malformed or altered is fetched once more before it is refused,
   since a transfer may have broken it; what is untrusted is refused at
   once, since fetching it again would not change who signed it. *)
type 'value step = Continue of 'value | Stop of remote_outcome

let ( let* ) step next = match step with Continue value -> next value | Stop outcome -> Stop outcome

let fetched cache request = match Remote_cache.fetch cache request with
  | Ok () -> Continue ()
  | Error Remote_cache.Absent -> Stop Absent
  | Error (Remote_cache.Unreachable reason) -> Stop (Unreachable reason)
  | Error (Remote_cache.Refused reason) -> Stop (Refused reason)

(* The key entry and the published index it names, fetched into [staging]:
   [Held] if this store holds a pack of that identity already. *)
let rec remote_index store cache ~key ~staging ~directory attempt =
  let again reason = if attempt = 1 then remote_index store cache ~key ~staging ~directory 2
    else Stop (Refused (reason ^ ", when fetched twice")) in
  let entry = Filename.concat staging ("key-" ^ string_of_int attempt) in
  match fetched cache {path = Remote_cache.key_path key; destination = entry; max_bytes = largest_key_entry} with
  | Stop (Refused reason) -> again ("the key entry: " ^ reason)
  | Stop ((Fetched _ | Held _ | Absent | Unreachable _) as outcome) -> Stop outcome
  | Continue () ->
      match parse_key_entry (In_channel.with_open_bin entry In_channel.input_all) with
      | None -> again "the key entry is malformed"
      | Some identity when Sys.file_exists (Filename.concat directory (identity ^ Pack.suffix)) -> Stop (Held identity)
      | Some identity ->
          let staged = Filename.concat staging (identity ^ Pack.suffix) in
          (try Unix.unlink staged with Unix.Unix_error _ -> ());
          match fetched cache {path = Remote_cache.pack_path (identity ^ Pack.suffix); destination = staged;
                               max_bytes = store.limits.max_bytes} with
          | Stop Absent -> again (Printf.sprintf "the key entry names the pack %s, which the cache does not hold" identity)
          | Stop (Refused reason) -> again ("the pack " ^ identity ^ ": " ^ reason)
          | Stop ((Fetched _ | Held _ | Unreachable _) as outcome) -> Stop outcome
          | Continue () ->
              match Pack.read_published ~max_bytes:store.limits.max_bytes staged with
              | published -> Continue (identity, published)
              | exception Pack.Another_format -> Stop (Refused ("the pack " ^ identity ^ " is of another pack format"))
              | exception Refusal.Refused {reason; _} -> again ("the pack " ^ identity ^ ": " ^ reason)

(* Fetch the segments of [published] this store lacks into [staging], at
   most {!Remote_cache.transfers} at once, each checked against its length
   and digest, then move them into the pack directory, so that a copy finds
   them held. A segment that does not match is fetched once more. *)
let remote_segments cache ~staging ~directory published =
  let rec fetch attempt wanted =
    if wanted = [] then Continue 0 else
    let requests = List.map (fun (file, _, length) ->
        let destination = Filename.concat staging file in
        (try Unix.unlink destination with Unix.Unix_error _ -> ());
        {Remote_cache.path = Remote_cache.pack_path file; destination; max_bytes = length}) wanted in
    let results = Remote_cache.fetch_all cache requests in
    let checked = List.map2 (fun ((file, digest, length) as segment) result ->
        let destination = Filename.concat staging file in
        match result with
        | Error Remote_cache.Absent -> segment, Error (Refused ("the segment " ^ file ^ " is missing"))
        | Error (Remote_cache.Unreachable reason) -> segment, Error (Unreachable reason)
        | Error (Remote_cache.Refused reason) -> segment, Error (Refused ("the segment " ^ file ^ ": " ^ reason))
        | Ok () ->
            if (Unix.stat destination).st_size <> length then
              segment, Error (Refused ("the segment " ^ file ^ " is not of the length its index gives"))
            else if not (String.equal (Digest.BLAKE256.file destination) digest) then
              segment, Error (Refused ("the segment " ^ file ^ " does not match its digest"))
            else (Unix.rename destination (Filename.concat directory file); segment, Ok length)) wanted results in
    let unreachable = List.find_map (fun (_, result) -> match result with
        | Error (Unreachable reason) -> Some reason
        | Error (Fetched _ | Held _ | Absent | Refused _) | Ok _ -> None) checked in
    match unreachable with
    | Some reason -> Stop (Unreachable reason)
    | None ->
        let bytes = List.fold_left (fun total (_, result) -> match result with Ok length -> total + length | Error _ -> total) 0 checked in
        let failed = List.filter_map (fun (segment, result) -> match result with
            | Error outcome -> Some (segment, outcome)
            | Ok _ -> None) checked in
        match failed with
        | [] -> Continue bytes
        | (_, outcome) :: _ when attempt = 2 ->
            Stop (match outcome with
                | Refused reason -> Refused (reason ^ ", when fetched twice")
                | Fetched _ | Held _ | Absent | Unreachable _ -> outcome)
        | failed ->
            let* more = fetch 2 (List.map fst failed) in
            Continue (bytes + more) in
  fetch 1 (List.filter (fun segment -> not (holds_segment directory segment)) (Pack.segments published))

let fetch_remote store cache ~key ~library ~library_digest =
  let attempt () =
    let directory = make_pack_directory store in
    let staging = Filename.temp_dir ~temp_dir:store.directory ~perms:0o700 temporary_prefix "-remote" in
    Fun.protect ~finally:(fun () -> Graded_core.File.remove_tree staging) (fun () ->
        let* identity, published = remote_index store cache ~key ~staging ~directory 1 in
        let header = Pack.header (Pack.published_pack published) in
        let* () =
          if not (String.equal header.library library) then
            Stop (Refused (Printf.sprintf "the pack %s is of the library %s" identity header.library))
          else if not (String.equal header.library_digest library_digest) then
            Stop (Refused (Printf.sprintf "the pack %s was built from other sources of the library" identity))
          else if not (this_build header) then
            Stop (Refused (Printf.sprintf "the pack %s was checked by another build of the kernel" identity))
          else Continue () in
        let* signer =
          match Builder_signature.verify ~namespace:Builder_signature.pack_namespace store.trust
                  ~message:(Pack.message ~trusted:Trusted_identity.digest ~identity) ~signature:(Pack.signature published) with
          | Ok signer -> Continue signer
          | Error reason -> Stop (Refused (Printf.sprintf "the pack %s: %s" identity reason)) in
        let* bytes = remote_segments cache ~staging ~directory published in
        ignore (Pack.copy ~secret:store.secret ~directory ~origin:(signed_origin signer) published);
        (* The copy is read at the next lookup, in this process too. *)
        Mutex.protect store.packs.pack_lock (fun () -> store.packs.pack_scanned <- neg_infinity; store.packs.listing <- None);
        Continue (Fetched {identity; builder = signer.builder.principal; fingerprint = signer.fingerprint;
                           bytes = bytes + (Unix.stat (Filename.concat staging (identity ^ Pack.suffix))).st_size})) in
  let outcome = match attempt () with
    | Continue outcome | Stop outcome -> outcome
    | exception (Refusal.Refused {reason; _} | Sys_error reason) -> Refused reason
    | exception Unix.Unix_error (error, _, _) -> Refused (unix_reason error) in
  let fetch = {cache = Remote_cache.to_string cache; remote_library = library; outcome} in
  Mutex.protect store.lock (fun () -> store.fetches <- fetch :: store.fetches);
  outcome

let remote_fetches store = Mutex.protect store.lock (fun () -> List.rev store.fetches)

type remote_publication = { packing : packing; key : string; uploaded : int; present : int }

let publish_remote store cache ~key ~library ~library_digest ~member ~signing_key =
  let staging = Filename.temp_dir ~perms:0o700 "graded-remote-publication-" "" in
  Fun.protect ~finally:(fun () -> Graded_core.File.remove_tree staging) (fun () ->
      let packing = publish_pack store ~library ~library_digest ~member ~signing_key ~destination:staging in
      match packing.pack_file, packing.pack_identity with
      | None, _ | _, None -> {packing; key; uploaded = 0; present = 0}
      | Some index, Some identity ->
          let failed failure =
            Refusal.refuse (Printf.sprintf "the remote cache %s cannot take the pack of library %s: %s"
                              (Remote_cache.to_string cache) library (Remote_cache.describe failure)) in
          let published = Pack.read_published ~max_bytes:store.limits.max_bytes index in
          let uploaded = ref 0 and present = ref 0 in
          (* Segments, then the index, then the key entry: a reader that
             finds a key finds everything it names. Each is named by its
             contents, so one the cache holds is the same file. *)
          let upload path source =
            match Remote_cache.holds cache path with
            | Ok true -> incr present
            | Ok false -> (match Remote_cache.publish cache ~path ~source with Ok () -> incr uploaded | Error failure -> failed failure)
            | Error failure -> failed failure in
          List.iter (fun (file, _, _) -> upload (Remote_cache.pack_path file) (Filename.concat (Filename.dirname index) file))
            (Pack.segments published);
          upload (Remote_cache.pack_path (identity ^ Pack.suffix)) index;
          let entry = Filename.concat staging "key" in
          Out_channel.with_open_bin entry (fun channel -> output_string channel (key_entry identity));
          (match Remote_cache.publish cache ~path:(Remote_cache.key_path key) ~source:entry with
           | Ok () -> incr uploaded
           | Error failure -> failed failure);
          {packing; key; uploaded = !uploaded; present = !present})

(* Seconds to the millisecond, as a JSON number. *)
let seconds value = J.Number (Printf.sprintf "%.3f" value)

let json store =
  let counts = usage store in
  let compared, differences = comparisons store in
  J.Object (["mode", J.String (if store.read then "cache" else if store.compare then "verify-images" else "verify"); "store", J.String store.directory;
            "sourceProofsExecuted", J.Bool (counts.accepted = 0 && counts.installed = 0); "sourceCommandsExecuted", J.Bool (counts.from_image + counts.partial + counts.from_source > 0);
            "theories", J.integer counts.theories; "declined", J.integer counts.declined;
            "hits", J.integer counts.hits; "misses", J.integer counts.misses; "unusable", J.integer counts.unusable;
            "installed", J.integer counts.installed; "installFailures", J.integer counts.install_failures;
            "fromImage", J.integer counts.from_image; "partial", J.integer counts.partial;
            "fromSource", J.integer counts.from_source;
            "fallbacks", J.Array (List.map (fun (reason, theories) ->
                J.Object ["reason", J.String reason; "theories", J.integer theories])
                (List.sort (fun (_, left) (_, right) -> compare right left) counts.fallbacks));
            "obligations", J.Object ["accepted", J.integer counts.accepted; "refused", J.integer counts.refused;
                                     "missing", J.integer counts.missing];
            "kernelAdmitted", J.integer (Kernel.Image.admitted ());
            "writes", J.integer counts.writes; "writeFailures", J.integer counts.write_failures;
            "encoding", J.integer counts.encoding; "queued", J.integer counts.queued; "queuedBytes", J.integer counts.queued_bytes;
            "peakQueuedBytes", J.integer counts.peak_queued_bytes;
            "bytesRead", J.integer counts.bytes_read; "bytesWritten", J.integer counts.bytes_written;
            "installSeconds", seconds counts.install_seconds;
            "imageSeconds", seconds counts.image_seconds; "sourceSeconds", seconds counts.source_seconds;
            "refusals", J.Array (List.map (fun (theory, reason) ->
                J.Object ["theory", J.String theory; "reason", J.String reason]) (refusals store));
            "trustedBuilders", J.integer (List.length (Builder_signature.keys store.trust));
            "sharedStores", J.Array (List.map (fun directory -> J.String directory) (shared_stores store));
            "copied", J.integer counts.copied;
            "packed", J.integer counts.packed; "pointed", J.integer counts.pointed;
            "packs", J.Array (List.map (fun (use : pack_use) ->
                J.Object (["library", J.String use.library; "identity", J.String use.identity; "path", J.String use.path;
                           "read", J.integer use.members_read;
                           "interface", (match use.interface with
                               | Some {view; digest} -> J.Object ["view", J.String view; "digest", J.String (Digest.BLAKE256.to_hex digest)]
                               | None -> J.Null)]
                          @ match use.signed_by with Some builder -> ["builder", J.String builder] | None -> [])) (packs_used store));
            "remote", J.Array (List.map (fun fetch ->
                let outcome, details = match fetch.outcome with
                  | Fetched {identity; builder; fingerprint; bytes} ->
                      "fetched", ["identity", J.String identity; "builder", J.String builder; "fingerprint", J.String fingerprint;
                                  "bytes", J.integer bytes]
                  | Held identity -> "held", ["identity", J.String identity]
                  | Absent -> "absent", []
                  | Unreachable reason -> "unreachable", ["reason", J.String reason]
                  | Refused reason -> "refused", ["reason", J.String reason] in
                J.Object (["cache", J.String fetch.cache; "library", J.String fetch.remote_library; "outcome", J.String outcome]
                          @ details)) (remote_fetches store));
            "trusted", J.Array (List.map (fun (use : builder_use) ->
                J.Object ["builder", J.String use.builder; "key", J.String use.public_key; "fingerprint", J.String use.fingerprint;
                          "theories", J.integer use.theories]) (trusted store))]
           @ if not store.compare then [] else
             ["verification", J.Object ["compared", J.integer compared; "agreed", J.integer (compared - List.length differences);
                                        "differences", J.Array (List.map (fun difference ->
                                            J.Object ["theory", J.String difference.differing; "builder", J.String difference.signer;
                                                      "fingerprint", J.String difference.signer_fingerprint;
                                                      "reason", J.String difference.reason]) differences)]])

let off_json () =
  J.Object ["mode", J.String "off"; "sourceProofsExecuted", J.Bool true; "sourceCommandsExecuted", J.Bool true;
            "kernelAdmitted", J.integer (Kernel.Image.admitted ())]

module For_test = struct
  let create ~secret ~frontend ?trust ?shared ~directory () = open_store ~secret ~frontend ?trust ?shared ~directory ()

  let publish ~prover store ~signing_key ~destination = publish_as ~prover store ~signing_key ~destination

  let publish_pack ~prover store ~library ~library_digest ~member ~signing_key ~destination =
    publish_pack_as ~prover store ~library ~library_digest ~member ~signing_key ~destination

  let frontend ?(parse_items = Parse_allowance.setting) () = frontend_identity parse_items

  let opened () = Atomic.get loose_opens + Pack.opened ()

  let submit store ~control ~key ~name encode =
    submit store ~control ~name (fun () -> Some {job_location = Portable key; job_name = name; bytes = encode (); timings = "0\n";
                                                  job_pointer = None})
end
