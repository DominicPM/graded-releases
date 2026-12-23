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

let file_format = 6
let magic = "GRADED-THEORY-IMAGE\n"
let suffix = ".gri"
let temporary_prefix = ".gri-write-"
let digest_length = Digest.BLAKE256.hash_length

type limits = { max_bytes : int; max_files : int; max_total_bytes : int; max_queued_bytes : int; max_encoders : int;
                max_encode_seconds : float }

let default_limits = {max_bytes = 1024 * 1024 * 1024; max_files = 65536;
                      max_total_bytes = 32 * 1024 * 1024 * 1024; max_queued_bytes = 256 * 1024 * 1024;
                      max_encoders = 4; max_encode_seconds = 600.}

type usage = {
  theories : int; declined : int; hits : int; misses : int; unusable : int;
  installed : int; install_failures : int; fallbacks : (string * int) list;
  from_image : int; partial : int; from_source : int;
  accepted : int; refused : int; missing : int;
  writes : int; write_failures : int; bytes_read : int; bytes_written : int;
  install_seconds : float; image_seconds : float; source_seconds : float; encoding : int; queued : int;
  queued_bytes : int; peak_queued_bytes : int;
}

let empty = {theories = 0; declined = 0; hits = 0; misses = 0; unusable = 0; installed = 0; install_failures = 0;
             fallbacks = []; from_image = 0; partial = 0; from_source = 0;
             accepted = 0; refused = 0; missing = 0; writes = 0; write_failures = 0; bytes_read = 0; bytes_written = 0;
             install_seconds = 0.; image_seconds = 0.; source_seconds = 0.; encoding = 0; queued = 0;
             queued_bytes = 0; peak_queued_bytes = 0}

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
type job = { job_location : location; job_name : string; bytes : string }

(* A checked theory whose image awaits an encoder domain. *)
type deferred = { deferred_name : string; encode_deferred : unit -> job option }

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

type image_bytes = Missing | Previously_refused | Read of string * Unix.stats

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
          let opened = Unix.fstat descriptor in
          if not (same_inode opened stat) || not (regular opened) || opened.st_size <> stat.st_size then
            Refusal.refuse "the image changed while it was opened";
          let bytes = Bytes.create opened.st_size in
          let rec fill offset =
            if offset < opened.st_size then
              match Unix.read descriptor bytes offset (opened.st_size - offset) with
              | 0 -> Refusal.refuse "the image ended early"
              | count -> fill (offset + count) in
          fill 0;
          Read (Bytes.unsafe_to_string bytes, opened))

(* Keep the store within its allowances, the least recently written first,
   and remove this writer's temporaries an interrupted write left. *)
let housekeeping store =
  let entries = Hashtbl.create 1024 and stale = ref [] in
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
            | _ -> ()
            | exception Unix.Unix_error _ -> ()
        done with End_of_file -> ());
  List.iter (fun path -> try Unix.unlink path with Unix.Unix_error _ -> ()) !stale;
  (* A variant must leave before its portable counterpart, which every
     frontend can read. Use the earlier of their times so a recent variant
     still has a chance to survive an older, unrelated portable record. *)
  let entries = Hashtbl.fold (fun name (time, size, path) files ->
      let portable = Option.bind (primary_filename name) (Hashtbl.find_opt entries) in
      let time, independent = match portable with
        | Some (primary_time, _, _) -> min time primary_time, false
        | None -> time, true in
      (time, independent, size, path) :: files) entries [] |> List.sort compare in
  let count = ref (List.length entries) and bytes = ref (List.fold_left (fun sum (_, _, size, _) -> sum + size) 0 entries) in
  List.iter (fun (_, _, size, path) ->
      if !count > store.limits.max_files || !bytes > store.limits.max_total_bytes then (
        (try Unix.unlink path with Unix.Unix_error _ -> ());
        decr count; bytes := !bytes - size)) entries

(* {2 The secret that seals a user's images} *)

let secret_length = 32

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

let write_bytes store location bytes =
  root store;
  let temporary = Filename.concat store.directory
      (Printf.sprintf "%s%d-%d-%s" temporary_prefix (Unix.getpid ()) (Domain.self () :> int)
         (Digest.BLAKE256.to_hex (Digest.BLAKE256.string (filename location ^ string_of_float (Unix.gettimeofday ()))))) in
  match with_descriptor temporary [Unix.O_WRONLY; O_CREAT; O_EXCL; O_CLOEXEC] 0o600 (fun descriptor ->
      let rec drain offset =
        if offset < String.length bytes then
          drain (offset + Unix.write_substring descriptor bytes offset (String.length bytes - offset)) in
      drain 0) with
  | () -> Unix.rename temporary (path store location)
  | exception error -> (try Unix.unlink temporary with Unix.Unix_error _ -> ()); raise error

(* {2 The file format}

   The magic line and file format, the key, the theory's name, the
   obligations as (command offset, ordinal, theorem, occurrences) tuples,
   the kernel image of their theorems, then either the whole theory ({!Theory.write_image}
   in {!Image_codec}'s encoding) with the identity of the front end that
   wrote it, or why it could not be recorded, and the BLAKE2b-256 digest of
   everything before it.  A theory recorded whole keeps its obligations too,
   for the readers that check its commands with their proofs from the image
   instead of installing it, as every reader under another front end must.
   Such a reader runs no proof, so each obligation also keeps what its proof
   reported of the names it reads, the occurrences a page links, as
   {!Image_codec} bytes of their own, readable in the signature of the
   lexical theory of the obligation. *)

(* What an obligation stores: its theorem's place in the kernel image and
   its proof's occurrences, as {!Image_codec.contents} wrote them. *)
type stored = { index : int; occurrences : string }

type whole = Whole of { frontend : string; contents : string } | Fallback of string

let add_int buffer n =
  let rec go n =
    if n < 0x80 then Buffer.add_char buffer (Char.unsafe_chr n)
    else (Buffer.add_char buffer (Char.unsafe_chr (n land 0x7f lor 0x80)); go (n lsr 7)) in
  if n < 0 then invalid_arg "theory image: negative integer" else go n

let add_string buffer text = add_int buffer (String.length text); Buffer.add_string buffer text

(* BLAKE2 is not open to length extension, so prefixing a fixed-length secret
   is a sound keyed digest. *)
let seal secret body = Digest.BLAKE256.string (secret ^ body)

let encode ~secret ~key ~name obligations kernel whole =
  let buffer = Buffer.create (String.length kernel + 1024) in
  Buffer.add_string buffer magic;
  add_int buffer file_format;
  Buffer.add_string buffer key;
  add_string buffer name;
  add_int buffer (List.length obligations);
  List.iteri (fun index (offset, ordinal, occurrences) ->
      add_int buffer offset; add_int buffer ordinal; add_int buffer index; add_string buffer occurrences) obligations;
  add_string buffer kernel;
  (match whole with
   | Whole {frontend; contents} -> add_int buffer 1; add_string buffer frontend; add_string buffer contents
   | Fallback reason -> add_int buffer 0; add_string buffer reason);
  let body = Buffer.contents buffer in
  body ^ seal secret body

let decode ~secret ~key ~name bytes =
  let length = String.length bytes in
  if length < digest_length then Refusal.refuse "the image is truncated";
  let body = String.sub bytes 0 (length - digest_length) in
  if not (String.equal (seal secret body) (String.sub bytes (length - digest_length) digest_length)) then
    Refusal.refuse "the image's seal does not match its contents and this user's secret";
  let position = ref 0 and length = String.length body in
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
  let count = int () in
  if count > length then fail "obligation count";
  let table = Hashtbl.create (max 16 count) in
  for _ = 1 to count do
    let offset = int () in
    let ordinal = int () in
    let index = int () in
    let occurrences = raw (int ()) in
    Hashtbl.replace table (offset, ordinal) {index; occurrences}
  done;
  let kernel = Kernel.Image.decode (raw (int ())) in
  let whole = match int () with
    | 0 -> Fallback (raw (int ()))
    | 1 -> let frontend = raw (int ()) in Whole {frontend; contents = raw (int ())}
    | _ -> fail "theory record" in
  if !position <> length then fail "trailer";
  Hashtbl.iter (fun _ {index; _} -> if index >= Kernel.Image.size kernel then fail "theorem reference") table;
  table, kernel, whole

(* {2 Keys} *)

let digest fields =
  let buffer = Buffer.create 256 in
  List.iter (add_string buffer) fields;
  Digest.BLAKE256.string (Buffer.contents buffer)

(* Whole records from different front ends may share the same proof key.
   This extra slot never replaces the portable record at that key. *)
let frontend_slot store key = Variant {key; frontend = digest ["graded-theory-image-frontend-slot"; store.frontend]}

let builtin_key name = digest ["graded-builtin-theory"; Theory_name.to_string name; Trusted_identity.digest]

let theory_key ~base ~name ~source ~imports =
  let imports = List.sort (fun (left, _) (right, _) -> String.compare left right) imports in
  digest (["graded-theory-image"; string_of_int file_format; string_of_int Kernel.Image.format;
           Trusted_identity.digest; base; Theory_name.to_string name; Digest.BLAKE256.string source;
           string_of_int (List.length imports)]
          @ List.concat_map (fun (name, key) -> [name; key]) imports)

let rec identity_key store ~base depth identity =
  if depth > 4096 then None else
  match Mutex.protect store.lock (fun () -> Keys.find_opt store.keys identity) with
  | Some key -> key
  | None ->
      let key = match L.identity_view identity with
        | L.Builtin_source name -> Some (builtin_key name)
        | Checked_source {reusable = false; _} -> None
        | Checked_source {name; source; imports; reusable = true} ->
            let imports = List.map (fun identity ->
                let name = match L.identity_view identity with
                  | L.Builtin_source name | Checked_source {name; _} -> Theory_name.to_string name in
                Option.map (fun key -> name, key) (identity_key store ~base (depth + 1) identity)) imports in
            if List.exists Option.is_none imports then None
            else Some (theory_key ~base ~name ~source:(Source.text source) ~imports:(List.map Option.get imports)) in
      Mutex.protect store.lock (fun () ->
          if Keys.length store.keys >= 65536 then Keys.clean store.keys;
          Keys.replace store.keys identity key);
      key

let key store (input : L.verification_input) =
  let base = match L.identity_view (snd input.verification_base) with
    | L.Builtin_source name -> builtin_key name
    | Checked_source _ -> invalid_arg "theory image: the loader's base must be built in" in
  let imports = List.map (fun (name, _, identity) ->
      Option.map (fun key -> Theory_name.to_string name, key) (identity_key store ~base 1 identity)) input.verification_imports in
  if List.exists Option.is_none imports then None
  else Some (theory_key ~base ~name:input.verification_document.name
               ~source:(Source.text input.verification_document.source) ~imports:(List.map Option.get imports))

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
  let outcome = match write_bytes store job.job_location job.bytes with
    | () -> Ok ()
    | exception (Refusal.Refused reason | Sys_error reason | Invalid_argument reason) -> Error reason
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
        | Search_control.Resource_limit {message = reason; _} | Refusal.Refused reason | Invalid_argument reason -> reason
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

let settled store =
  store.encoders = 0 && not store.writing && Queue.is_empty store.jobs && Queue.is_empty store.deferred

let drain store =
  Mutex.protect store.lock (fun () ->
      while not (settled store) do Condition.wait store.wake store.lock done)

let close store =
  let domains = Mutex.protect store.lock (fun () ->
      while not (settled store) do Condition.wait store.wake store.lock done;
      store.stopping <- true;
      Condition.broadcast store.wake;
      let domains = Option.to_list store.worker @ store.encoder_domains in
      store.worker <- None;
      store.encoder_domains <- [];
      domains) in
  List.iter (fun domain -> try Domain.join domain with _ -> ()) domains

let open_store ~secret ~frontend ?(limits = default_limits) ?(read = true) ?housekeeping:(tidy = true) ~directory () =
  if String.length secret <> secret_length then invalid_arg "theory image secret must be 32 bytes";
  if limits.max_bytes < 1 || limits.max_files < 1 || limits.max_total_bytes < 1 || limits.max_queued_bytes < 1
     || limits.max_encoders < 1 || not (limits.max_encode_seconds > 0.) then
    invalid_arg "theory image allowances must be positive";
  if directory = "" then invalid_arg "theory image store directory must be nonempty";
  let directory = if Filename.is_relative directory then Filename.concat (Sys.getcwd ()) directory else directory in
  let root = make_root directory in
  let store = {directory; secret; frontend; limits; read; housekeeping = tidy; lock = Mutex.create (); root; counts = empty;
               recent = []; keys = Keys.create 1024; refused_variants = Hashtbl.create 16;
               jobs = Queue.create (); wake = Condition.create (); worker = None; deferred = Queue.create ();
               encoder_domains = []; stopping = false; encoders = 0; deferring = 0;
               writing = false; queued_bytes = 0; since_housekeeping = 0} in
  if tidy then (try housekeeping store with _ -> ());
  store

let create ~secret ?limits ?read ?housekeeping ~directory () =
  ignore (authority ());
  open_store ~secret ~frontend:Frontend_identity.digest ?limits ?read ?housekeeping ~directory ()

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
let install ~imported_uri ~imported_theory ~results (document : Theory_syntax.t) contents initial =
  let kernel, payload = Image_codec.kernel contents in
  let stages = Kernel.Image.stages (authority ()) (Theory.signature initial) kernel in
  let reader = Image_codec.reader ~authority:(authority ()) ~source:document.source ~imported_uri ~imported_theory kernel stages payload in
  let theory = Theory.read_image reader initial in
  (* What its pages show of each command, for a reader that shows them. *)
  let results = if results then Theory_document.read_presentation reader document theory
    else (Image_codec.skip_rest reader; []) in
  Image_codec.finish reader;
  Theory_document.installed ~results document ~initial theory

(* Look up checked sources in the exact transitive import closure that the
   image key binds. Each lookup index walks the closure only on demand. *)
let imported_sources project (input : L.verification_input) =
  let sources = Hashtbl.create 64 in
  let pending = ref [List.map (fun (_, _, identity) -> identity) input.verification_imports] in
  (* Keep the depth-first order for older ranges that identify a source by
     its URI. A lookup resumes the walk only for an unseen key. *)
  let rec seek key remaining rest =
    match remaining with
    | [] ->
        (match rest with
         | [] -> pending := []; None
         | next :: rest -> seek key next rest)
    | identity :: siblings ->
        match L.identity_view identity with
        | L.Builtin_source _ -> seek key siblings rest
        | Checked_source {name; source; imports; _} ->
            let entry = project name source in
            if Hashtbl.mem sources entry then seek key siblings rest
            else (
              Hashtbl.add sources entry (name, source);
              if key = entry then (
                pending := imports :: siblings :: rest;
                Some (name, source))
              else seek key imports (siblings :: rest)) in
  fun key ->
    match Hashtbl.find_opt sources key with
    | Some _ as found -> found
    | None ->
        match !pending with
        | [] -> None
        | next :: rest -> seek key next rest

(* The record of a checked theory, or why it has none: the theory, then what
   its pages show of each command. *)
let record store ~imported (checked : Theory_document.checked) =
  match
    let writer = Image_codec.writer ~source:checked.document.source ~imported () in
    Theory.write_image writer checked.theory;
    Theory_document.write_presentation writer checked;
    Image_codec.contents writer ~origin:(Theory.signature checked.initial) (Theory.signature checked.theory)
  with
  | contents -> Whole {frontend = store.frontend; contents}
  | exception Image_codec.Unsupported reason -> Fallback reason
  | exception (Refusal.Refused reason | Invalid_argument reason) -> Fallback ("recording it failed: " ^ reason)

(* The occurrences an obligation's proof reported, as bytes of their own:
   its types are read in the signature of the lexical theory that proves
   it, whichever theory has the obligation's image. *)
let write_occurrences ~source ~imported signature occurrences =
  let writer = Image_codec.writer ~source ~imported () in
  Theory_document.write_proof_occurrences writer occurrences;
  Image_codec.contents writer ~origin:signature signature

let read_occurrences ~source ~imported_theory signature bytes =
  let kernel, payload = Image_codec.kernel bytes in
  let stages = Kernel.Image.stages (authority ()) signature kernel in
  let reader = Image_codec.reader ~authority:(authority ()) ~source ~imported_theory kernel stages payload in
  let occurrences = Theory_document.read_proof_occurrences reader in
  Image_codec.finish reader;
  occurrences

let verifier ?(whole = fun _ -> true) ?(results = false) store (input : L.verification_input) =
  if store.read && Kernel.Image.disabled () then None else (
    change store (fun counts -> {counts with theories = counts.theories + 1});
    let document = input.verification_document in
    let name = Theory_name.to_string document.name in
    match key store input with
    | None | (exception Invalid_argument _) ->
        change store (fun counts -> {counts with declined = counts.declined + 1}); None
    | Some key ->
        let started = now () in
        let exact_frontend = function
          | Whole {frontend; _} -> String.equal frontend store.frontend
          | Fallback _ -> false in
        let read_record slot =
          let unusable reason =
            change store (fun counts -> {counts with unusable = counts.unusable + 1});
            refuse store name reason;
            Error () in
          match read_bytes store slot with
          | Missing -> Ok None
          | Previously_refused -> Error ()
          | Read (bytes, stat) ->
              let invalid reason = remember_refusal store slot stat; unusable reason in
              let fits_slot whole =
                match slot with
                | Portable _ -> true
                | Variant _ -> exact_frontend whole in
              (match decode ~secret:store.secret ~key ~name bytes with
               | (_, _, whole) as image ->
                   if fits_slot whole then Ok (Some (image, String.length bytes))
                   else invalid "the variant does not contain a matching whole record"
               | exception (Refusal.Refused reason | Image_codec.Malformed reason) ->
                   invalid reason)
          | exception (Refusal.Refused reason | Sys_error reason) -> unusable reason
          | exception Unix.Unix_error (error, operation, _) ->
              unusable (operation ^ ": " ^ Unix.error_message error) in
        let portable_slot = Portable key and variant = frontend_slot store key in
        let found, write_slot =
          if not store.read then None, portable_slot
          else
            let portable ~variant_missing =
              match read_record portable_slot with
              | Ok (Some ((_, _, whole), _) as hit) ->
                  let slot = match whole with
                    | Whole _ when not (exact_frontend whole) -> variant
                    | Whole _ | Fallback _ -> portable_slot in
                  hit, slot
              | Ok None ->
                  if variant_missing then change store (fun counts -> {counts with misses = counts.misses + 1});
                  None, portable_slot
              | Error () -> None, portable_slot in
            let chosen, slot = match read_record variant with
              | Ok (Some _ as hit) -> hit, variant
              | Ok None -> portable ~variant_missing:true
              | Error () -> portable ~variant_missing:false in
            match chosen with
            | Some (image, bytes) ->
                change store (fun counts -> {counts with hits = counts.hits + 1;
                                                         bytes_read = counts.bytes_read + bytes});
                Some image, slot
            | None -> None, slot in
        (* Every obligation's theorem, as the check proved it or took it from
           the image, by command offset and ordinal. *)
        let proved = Hashtbl.create 64 and proved_lock = Mutex.create () in
        let accepted = Atomic.make 0 and refused = Atomic.make 0 and missing = Atomic.make 0 in
        let failed_install = Atomic.make false in
        (* A whole record stands in for elaborating the source, which only
           the front end that wrote it would elaborate to the same theory. *)
        let superseded = match found with
          | Some (_, _, (Whole _ as whole)) -> not (exact_frontend whole)
          | Some (_, _, Fallback _) | None -> false in
        let imported_theory = lazy (let by_theory = imported_sources (fun name _ -> name) input in
                                    fun name -> Option.map snd (by_theory name)) in
        let image = Option.map (fun (table, kernel, _) ->
            {Theory_document.image_theorem = (fun (command : Theory_syntax.command) ordinal signature ->
                 match Hashtbl.find_opt table (command.range.start, ordinal) with
                 | None -> Atomic.incr missing; None
                 | Some {index; occurrences} -> (
                     match
                       let theorem = Kernel.Image.theorem (authority ()) signature kernel index in
                       theorem, read_occurrences ~source:document.source ~imported_theory:(Lazy.force imported_theory) signature occurrences
                     with
                     | theorem, reported -> Some {Theory_document.stored_theorem = theorem; stored_occurrences = reported}
                     | exception (Refusal.Refused reason | Image_codec.Malformed reason) ->
                         Atomic.incr refused; refuse store name reason; None));
             image_outcome = (fun _ _ certified ->
                 if certified then Atomic.incr accepted
                 else (Atomic.incr refused; refuse store name "a stored theorem does not certify its obligation"))}) found in
        Some {L.image;
              observe_proved = (fun (obligation : Theory_document.proved_obligation) ->
                  Mutex.protect proved_lock (fun () ->
                      Hashtbl.replace proved (obligation.command.range.start, obligation.ordinal)
                        (obligation.certificate, obligation.proof_occurrences, Theory.signature obligation.language)));
              install = (fun initial ->
                  match found with
                  | Some (_, _, Whole {contents; _}) when whole document.name && not superseded -> (
                      let by_uri = imported_sources (fun _ source -> Source.uri source) input in
                      let by_theory = imported_sources (fun name _ -> name) input in
                      let imported_uri uri = Option.map snd (by_uri uri) in
                      let imported_theory name = Option.map snd (by_theory name) in
                      match install ~imported_uri ~imported_theory ~results document contents initial with
                      | checked ->
                          let elapsed = now () -. started in
                          change store (fun counts -> {counts with installed = counts.installed + 1;
                                                                   install_seconds = counts.install_seconds +. elapsed});
                          Some checked
                      | exception exn when not (Control_exception.is_control exn) ->
                          Atomic.set failed_install true;
                          change store (fun counts -> {counts with install_failures = counts.install_failures + 1});
                          refuse store name ("installing its image: " ^ (match exn with
                              | Refusal.Refused reason | Invalid_argument reason | Image_codec.Malformed reason -> reason
                              | exn -> Printexc.to_string exn));
                          None)
                  | Some (_, _, Whole _) when superseded && whole document.name ->
                      fallback store "another build of the front end recorded it"; None
                  | Some (_, _, Fallback reason) -> fallback store reason; None
                  | Some (_, _, Whole _) | None -> None);
              complete_theory = (fun (checked : Theory_document.checked) ->
                  let elapsed = now () -. started in
                  let accepted = Atomic.get accepted and refused = Atomic.get refused and missing = Atomic.get missing in
                  (* A theory loads from its image when the image discharged
                     every proof, or it read the image and has no proof to run.
                     A requested root always runs its proofs, even when its
                     image was read, and so counts as checked from source. *)
                  let unproved = Mutex.protect proved_lock (fun () -> Hashtbl.length proved = 0) in
                  let whole_proofs = refused = 0 && missing = 0
                                     && (not checked.source_checked || (Option.is_some found && unproved)) in
                  change store (fun counts ->
                      let counts = {counts with accepted = counts.accepted + accepted; refused = counts.refused + refused;
                                                missing = counts.missing + missing} in
                      if whole_proofs then {counts with from_image = counts.from_image + 1; image_seconds = counts.image_seconds +. elapsed}
                      else if accepted > 0 then {counts with partial = counts.partial + 1; source_seconds = counts.source_seconds +. elapsed}
                      else {counts with from_source = counts.from_source + 1; source_seconds = counts.source_seconds +. elapsed});
                  (* An image every offered theorem of which was usable, and
                     whose record this front end can install, is already
                     current; any other is written again. *)
                  if Option.is_none found || refused > 0 || missing > 0 || Atomic.get failed_install || superseded then (
                    (* What the image needs, taken now: the encoding may
                       outlive this session, whose proved obligations
                       [close_verification] forgets. *)
                    let by_snapshot = imported_sources (fun _ source -> Source.identity source) input in
                    let imported source = Option.map fst (by_snapshot (Source.identity source)) in
                    let first = Option.is_none found in
                    let proved = Mutex.protect proved_lock (fun () ->
                        Hashtbl.fold (fun position proof found -> (position, proof) :: found) proved []) in
                    submit store ~control:input.verification_control ~name (fun () ->
                        let whole = record store ~imported checked in
                        (match whole with Fallback reason when first -> fallback store reason | Fallback _ | Whole _ -> ());
                        if write_slot = variant && not (exact_frontend whole) then None else
                        let signature = Theory.signature checked.theory in
                        let obligations =
                          List.filter (fun (_, (theorem, _, _)) -> Kernel.Signature.admits signature theorem) proved
                          |> List.sort (fun (left, _) (right, _) -> compare left right) in
                        let source = checked.document.source in
                        let positions = List.map (fun ((offset, ordinal), (_, occurrences, language)) ->
                            offset, ordinal, write_occurrences ~source ~imported language occurrences) obligations in
                        match encode ~secret:store.secret ~key ~name positions
                                (Kernel.Image.encode signature (List.map (fun (_, (theorem, _, _)) -> theorem) obligations)) whole with
                        | bytes when String.length bytes <= store.limits.max_bytes ->
                            (* The key binds the exact source checked, so the image is
                               written at once, whether or not the loader goes on to
                               publish this check: a load cancelled or superseded
                               later still keeps every image it has earned. *)
                            Some {job_location = write_slot; job_name = name; bytes}
                        | _ ->
                            change store (fun counts -> {counts with write_failures = counts.write_failures + 1});
                            None
                        | exception (Refusal.Refused reason | Invalid_argument reason) ->
                            change store (fun counts -> {counts with write_failures = counts.write_failures + 1});
                            refuse store name ("encoding its image: " ^ reason);
                            None)));
              close_verification = (fun () -> Mutex.protect proved_lock (fun () -> Hashtbl.reset proved))})

let reads store = store.read

let usage store = Mutex.protect store.lock (fun () ->
    {store.counts with encoding = Queue.length store.deferred + store.deferring; queued = Queue.length store.jobs;
                       queued_bytes = store.queued_bytes})
let refusals store = Mutex.protect store.lock (fun () -> store.recent)

(* Seconds to the millisecond, as a JSON number. *)
let seconds value = J.Number (Printf.sprintf "%.3f" value)

let json store =
  let counts = usage store in
  J.Object ["mode", J.String (if store.read then "cache" else "verify"); "store", J.String store.directory;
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
                J.Object ["theory", J.String theory; "reason", J.String reason]) (refusals store))]

let off_json () =
  J.Object ["mode", J.String "off"; "sourceProofsExecuted", J.Bool true; "sourceCommandsExecuted", J.Bool true;
            "kernelAdmitted", J.integer (Kernel.Image.admitted ())]

module For_test = struct
  let create ~secret ~frontend ~directory () = open_store ~secret ~frontend ~directory ()

  let submit store ~control ~key ~name encode =
    submit store ~control ~name (fun () -> Some {job_location = Portable key; job_name = name; bytes = encode ()})
end
