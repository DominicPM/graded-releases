[@@@warning "+4"]

open Graded

(* A store in a directory is read in place. A store an HTTP(S) server
   serves is read through {!Remote_cache}: each file is fetched into a
   private mirror directory, made when first needed and removed when the
   process exits, and read from there. *)
type backend = Local of string | Served of { mirror : string Lazy.t }

type t = { location : string; cache : Remote_cache.t; backend : backend }

let marker = "graded-library-store"

let marker_text = "graded library store 1\n"

let fetched root = Filename.concat (Filename.concat root ".graded") "libraries"

let location store = store.location

let cache store = store.cache

let packs store = match store.backend with
  | Local directory -> Some (Filename.concat directory "packs")
  | Served _ -> None

let ( let* ) = Result.bind

let absolute path = if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path

let read_file path = In_channel.with_open_bin path In_channel.input_all

(* The paths of a store's files, relative to its directory or URL. *)
let object_file digest = String.concat "/" ["objects"; String.sub digest 0 2; digest]

let listing_file ~name ~digest = String.concat "/" ["libraries"; name; digest ^ ".sources"]

let release_file ~name ~version = String.concat "/" ["libraries"; name; "releases"; version]

(* A file of the store, as a diagnostic names it. *)
let shown store relative = match store.backend with
  | Local directory -> Filename.concat directory relative
  | Served _ -> store.location ^ "/" ^ relative

(* The largest marker or release record, and the largest listing or source
   file, a served store may give. *)
let largest_record = 4096

let largest_file = 1 lsl 28

let mirror_of mirror relative = Filename.concat (Lazy.force mirror) relative

let served_failure store relative failure =
  Printf.sprintf "the library store %s cannot give %s: %s" store.location relative (Remote_cache.describe failure)

(* The content of one of the store's files, [None] if it holds none. *)
let read ?(max_bytes = largest_file) store relative =
  match store.backend with
  | Local directory -> (match read_file (Filename.concat directory relative) with
      | text -> Ok (Some text)
      | exception Sys_error _ -> Ok None)
  | Served {mirror} ->
      let path = mirror_of mirror relative in
      let fetched =
        if Sys.file_exists path then Ok ()
        else begin
          Graded_core.File.make_directory (Filename.dirname path);
          Remote_cache.fetch store.cache {path = relative; destination = path; max_bytes}
        end in
      match fetched with
      | Ok () -> (match read_file path with
          | text -> Ok (Some text)
          | exception Sys_error reason -> Error reason)
      | Error Absent -> Ok None
      | Error (Unreachable _ | Refused _ as failure) -> Error (served_failure store relative failure)

(* Read a file named by a digest that [matches] checks: a served store's
   copy that does not match is fetched once more, since it may have been
   altered on its way. *)
let read_named store relative ~matches =
  let outcome = read store relative in
  match outcome, store.backend with
  | Ok (Some text), Served {mirror} when not (matches text) ->
      (try Sys.remove (mirror_of mirror relative) with Sys_error _ -> ());
      read store relative
  | (Ok (Some _ | None) | Error _), (Local _ | Served _) -> outcome

let check_marker store =
  match read ~max_bytes:largest_record store marker with
  | Ok (Some text) when String.equal text marker_text -> Ok store
  | Ok (Some _) ->
      Error (Printf.sprintf "%s is a library store of another format: its %s file is not this format's" store.location marker)
  | Ok None -> Error (Printf.sprintf "%s is not a library store: it holds no %s file" store.location marker)
  | Error reason -> Error reason

let open_local directory =
  let directory = absolute directory in
  check_marker {location = directory; cache = Remote_cache.directory directory; backend = Local directory}

let mirror () =
  let directory = Filename.temp_dir ~perms:0o700 "graded-library-store" "" in
  at_exit (fun () -> Graded_core.File.remove_tree directory);
  directory

let served text = String.starts_with ~prefix:"http://" text || String.starts_with ~prefix:"https://" text

let open_store text =
  if served text then
    let* cache = Remote_cache.parse text in
    check_marker {location = Remote_cache.to_string cache; cache; backend = Served {mirror = lazy (mirror ())}}
  else open_local text

(* Write a file readable by everyone by atomic rename of a temporary beside
   it, so that a reader sees it whole or not at all. *)
let write_file path text =
  Graded_core.File.make_directory (Filename.dirname path);
  let temporary = Printf.sprintf "%s.%d.%d.tmp" path (Unix.getpid ()) (Random.bits ()) in
  match
    Out_channel.with_open_gen [Open_wronly; Open_creat; Open_excl; Open_binary] 0o644 temporary
      (fun channel -> Out_channel.output_string channel text);
    Unix.rename temporary path
  with
  | () -> ()
  | exception error -> (try Sys.remove temporary with Sys_error _ -> ()); raise error

let hex_digest text = Digest.BLAKE256.to_hex (Digest.BLAKE256.string text)

let is_hex text = String.length text = 64 && String.for_all (function '0' .. '9' | 'a' .. 'f' -> true | _ -> false) text

(* A path a listing may name: the manifest, or a theory file beneath the
   root, each component an ordinary name. *)
let valid_path path =
  String.equal path Library.manifest_file
  || (Filename.check_suffix path ".grd"
      && List.for_all (fun component -> component <> "" && component.[0] <> '.' && not (String.contains component '\\'))
           (String.split_on_char '/' path))

let parse_listing ~what text =
  let lines = String.split_on_char '\n' text in
  let lines = match List.rev lines with "" :: rest -> List.rev rest | _ -> lines in
  let* sources = List.fold_left (fun parsed line ->
      let* parsed = parsed in
      match String.index_opt line '\000' with
      | Some at ->
          let path = String.sub line 0 at and digest = String.sub line (at + 1) (String.length line - at - 1) in
          if not (valid_path path) then Error (Printf.sprintf "%s names the path %S, which is no manifest or theory file" what path)
          else if not (is_hex digest) then Error (Printf.sprintf "%s gives %s a malformed digest" what path)
          else Ok ((path, digest) :: parsed)
      | None -> Error (Printf.sprintf "%s holds a malformed line" what)) (Ok []) lines in
  let sources = List.rev sources in
  let rec ordered = function
    | (first, _) :: ((second, _) :: _ as rest) -> String.compare first second < 0 && ordered rest
    | [_] | [] -> true in
  if not (ordered sources) then Error (Printf.sprintf "%s does not list its paths once each, in byte order" what)
  else if not (List.mem_assoc Library.manifest_file sources) then Error (Printf.sprintf "%s lists no %s" what Library.manifest_file)
  else Ok sources

(* The content a store holds under this digest, checked against it. *)
let content store digest =
  let relative = object_file digest in
  let matches text = String.equal (hex_digest text) digest in
  match read_named store relative ~matches with
  | Ok (Some text) when matches text -> Ok text
  | Ok (Some _) -> Error (Printf.sprintf "the file %s does not match the digest that names it" (shown store relative))
  | Ok None -> Error (Printf.sprintf "the store %s lacks the file %s" store.location (shown store relative))
  | Error reason -> Error reason

type release = New | Unchanged | Replaced of string

type publication = { name : string; version : string; digest : string; written : int; present : int; release : release }

let publish ~root ~version destination =
  let* () =
    if served destination then
      Error (Printf.sprintf "a library is published into a store's directory, not its URL %s: publish into the directory \
                             its server serves" destination)
    else Ok () in
  let destination = absolute destination in
  let* manifest = Library.read_manifest root in
  let* store =
    if Sys.file_exists (Filename.concat destination marker) then open_local destination
    else if Sys.file_exists destination && Sys.readdir destination <> [||] then
      Error (Printf.sprintf "%s is not a library store: it holds no %s file, and is not empty" destination marker)
    else (Graded_core.File.make_directory destination; write_file (Filename.concat destination marker) marker_text;
          open_local destination) in
  let path relative = Filename.concat destination relative in
  match
    let sources = Library_lock.sources root in
    let written = ref 0 and present = ref 0 in
    List.iter (fun (relative, digest) ->
        let target = path (object_file digest) in
        if Sys.file_exists target then incr present
        else begin
          let text = read_file (Filename.concat root relative) in
          if not (String.equal (hex_digest text) digest) then
            failwith (Printf.sprintf "%s changed while it was published" (Filename.concat root relative));
          write_file target text;
          incr written
        end) sources;
    let listing = Library_lock.listing sources in
    let digest = Library_lock.digest_of_listing listing in
    let listed = path (listing_file ~name:manifest.name ~digest) in
    if not (Sys.file_exists listed) then write_file listed listing;
    let record = path (release_file ~name:manifest.name ~version) in
    let release = match String.trim (read_file record) with
      | named when String.equal named digest -> Unchanged
      | named when Option.is_some (Release.development version) -> write_file record (digest ^ "\n"); Replaced named
      | named ->
          failwith (Printf.sprintf "the store %s already records release %s of the library %s with the sources %s; a \
                                    release is never published again with other sources" store.location version manifest.name named)
      | exception Sys_error _ -> write_file record (digest ^ "\n"); New in
    {name = manifest.name; version; digest; written = !written; present = !present; release}
  with
  | publication -> Ok publication
  | exception (Failure reason | Sys_error reason) -> Error reason
  | exception Unix.Unix_error (error, _, path) -> Error (Printf.sprintf "%s: %s" path (Unix.error_message error))

let release store ~name ~version =
  let* recorded = read ~max_bytes:largest_record store (release_file ~name ~version) in
  match recorded with
  | Some text ->
      let digest = String.trim text in
      if is_hex digest then Ok (Some digest)
      else Error (Printf.sprintf "the store %s records release %s of the library %s malformed" store.location version name)
  | None -> Ok None

type entry = { store : t; name : string; digest : string; manifest : Library.manifest; sources : (string * string) list }

let entry store ~name ~digest =
  if not (is_hex digest) then Error (Printf.sprintf "%S is not the digest of a library's sources" digest)
  else
    let relative = listing_file ~name ~digest in
    let path = shown store relative in
    let matches text = String.equal (Library_lock.digest_of_listing text) digest in
    let* listing = read_named store relative ~matches in
    match listing with
    | None -> Ok None
    | Some text ->
        if not (matches text) then
          Error (Printf.sprintf "the listing %s does not match the digest that names it" path)
        else
          let* sources = parse_listing ~what:("the listing " ^ path) text in
          let* text = content store (List.assoc Library.manifest_file sources) in
          let* manifest = Library.parse_manifest ~path:(Printf.sprintf "of %s at %s in the store %s" name digest store.location) text in
          if not (String.equal manifest.name name) then
            Error (Printf.sprintf "the store %s lists under the library %s the sources of the library %s" store.location name manifest.name)
          else Ok (Some {store; name; digest; manifest; sources})

let searched stores = String.concat ", " (List.map location stores)

let resolve ~stores ~version ~locked (manifest : Library.manifest) =
  if stores = [] then Error "no library store is configured: name one with --store DIRECTORY"
  else
    (* The first store holding a library's sources at this digest. *)
    let at name digest ~missing =
      let rec first = function
        | [] -> Error missing
        | store :: rest ->
            let* found = entry store ~name ~digest in
            match found with Some entry -> Ok entry | None -> first rest in
      first stores in
    let find name =
      match locked name with
      | Some digest ->
          at name digest ~missing:(Printf.sprintf "the lock file pins the library %s to the sources %s, which no library \
                                                   store holds (searched %s)" name digest (searched stores))
      | None ->
          let rec first = function
            | [] -> Error (Printf.sprintf "no library store records release %s of the library %s (searched %s)" version name
                             (searched stores))
            | store :: rest ->
                let* recorded = release store ~name ~version in
                match recorded with
                | Some digest ->
                    at name digest ~missing:(Printf.sprintf "the store %s records release %s of the library %s with the \
                                                             sources %s, which it does not hold" store.location version name digest)
                | None -> first rest in
          first stores in
    let rec visit path resolved name =
      if List.exists (fun (entry : entry) -> String.equal entry.name name) resolved then Ok resolved
      else if List.mem name path then
        Error (Printf.sprintf "the libraries' requirements form a cycle: %s" (String.concat " requires " (List.rev (name :: path))))
      else
        let* entry = find name in
        let* () = Library.check_pin ~prover:Release.version entry.manifest in
        let* resolved = List.fold_left (fun resolved required ->
            let* resolved = resolved in visit (name :: path) resolved required) (Ok resolved) entry.manifest.requires in
        Ok (resolved @ [entry]) in
    List.fold_left (fun resolved required -> let* resolved = resolved in visit [manifest.name] resolved required)
      (Ok []) manifest.requires

let contents entry ~digest = content entry.store digest

type placement = Placed | Present

(* Fetch into a served store's mirror, at most {!Remote_cache.transfers} at
   once, every file of the entry's sources it lacks, so that they are not
   asked for one at a time. What is absent or altered is found by the reads
   that follow; a store that cannot be reached stops the fetch. *)
let prefetch entry =
  match entry.store.backend with
  | Local _ -> Ok ()
  | Served {mirror} ->
      let requests = List.filter_map (fun digest ->
          let path = object_file digest in
          let destination = mirror_of mirror path in
          if Sys.file_exists destination then None
          else begin
            Graded_core.File.make_directory (Filename.dirname destination);
            Some {Remote_cache.path; destination; max_bytes = largest_file}
          end) (List.sort_uniq String.compare (List.map snd entry.sources)) in
      let failures = List.combine requests (Remote_cache.fetch_all entry.store.cache requests) in
      match List.find_map (function
          | (request : Remote_cache.request), Error (Remote_cache.Unreachable _ as failure) -> Some (request.path, failure)
          | _, (Ok () | Error (Remote_cache.Absent | Remote_cache.Refused _)) -> None) failures with
      | Some (path, failure) -> Error (served_failure entry.store path failure)
      | None -> Ok ()

let place entry ~destination =
  let destination = absolute destination in
  let current = Sys.file_exists (Filename.concat destination Library.manifest_file)
                && (try String.equal (Library_lock.digest destination) entry.digest with Sys_error _ -> false) in
  if current then Ok Present
  else
    let parent = Filename.dirname destination and base = Filename.basename destination in
    let temporary = Filename.concat parent (Printf.sprintf ".%s.%d.%d.tmp" base (Unix.getpid ()) (Random.bits ())) in
    let replaced = Filename.concat parent (Printf.sprintf ".%s.%d.%d.old" base (Unix.getpid ()) (Random.bits ())) in
    match
      Graded_core.File.make_directory parent;
      let* () = prefetch entry in
      let* () = List.fold_left (fun outcome (relative, digest) ->
          let* () = outcome in
          let* text = content entry.store digest in
          let target = Filename.concat temporary relative in
          Graded_core.File.make_directory (Filename.dirname target);
          Out_channel.with_open_bin target (fun channel -> Out_channel.output_string channel text);
          Ok ()) (Ok ()) entry.sources in
      let written = Library_lock.digest temporary in
      if not (String.equal written entry.digest) then
        Error (Printf.sprintf "the sources of the library %s written from the store %s have the digest %s, not %s"
                 entry.name entry.store.location written entry.digest)
      else begin
        if Sys.file_exists destination then Unix.rename destination replaced;
        Unix.rename temporary destination;
        Graded_core.File.remove_tree replaced;
        Ok Placed
      end
    with
    | outcome -> Graded_core.File.remove_tree temporary; outcome
    | exception (Sys_error reason | Failure reason) -> Graded_core.File.remove_tree temporary; Error reason
    | exception Unix.Unix_error (error, _, path) ->
        Graded_core.File.remove_tree temporary;
        Error (Printf.sprintf "%s: %s" path (Unix.error_message error))
