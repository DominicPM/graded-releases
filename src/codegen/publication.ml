[@@@warning "+4"]

open Graded
module File_tree = Graded_host.File_tree
module J = Graded_wire.Json
type t = {path : string; storage : string; manifest : J.t}
exception Refused of Problem.t list
let refuse code message = raise (Refused [Problem.make code message])
let digest text = Digest.BLAKE256.to_hex (Digest.BLAKE256.string text)
(* A staging directory is named for the process that made it, so that a
   later publication beside it can tell that its maker was killed before it
   could remove it, as nothing can catch SIGKILL. A directory is renamed out
   of this form before a link names it, so that no sweep removes a published
   generation. *)
let generation_prefix = ".graded-generation-"
let staging_prefix = generation_prefix ^ "pending-"

let running pid =
  match Unix.kill pid 0 with
  | () -> true
  | exception Unix.Unix_error (Unix.ESRCH, _, _) -> false
  | exception Unix.Unix_error _ -> true

let abandoned_stage name =
  if not (String.starts_with ~prefix:staging_prefix name) then None else
  let rest = String.sub name (String.length staging_prefix) (String.length name - String.length staging_prefix) in
  match String.index_opt rest '-' with
  | None -> None
  | Some dash -> (match int_of_string_opt (String.sub rest 0 dash) with
      | Some pid when pid > 0 && pid <> Unix.getpid () && not (running pid) -> Some pid
      | Some _ | None -> None)

(* Remove the staging directories that this user's dead processes left
   beside the output. *)
let sweep parent =
  Array.iter (fun name -> if Option.is_some (abandoned_stage name) then
      let path = Filename.concat parent name in
      try
        let stat = Unix.lstat path in
        if stat.st_kind = Unix.S_DIR && stat.st_uid = Unix.getuid () then File_tree.remove path
      with Unix.Unix_error _ | Sys_error _ -> ()) (try Sys.readdir parent with Sys_error _ -> [||])

(* Make the entries of a directory durable. A file system that cannot
   synchronise a directory is taken to need no more. *)
let synchronise path =
  match Unix.openfile path [Unix.O_RDONLY] 0 with
  | exception Unix.Unix_error _ -> ()
  | descriptor ->
      Fun.protect ~finally:(fun () -> Unix.close descriptor) (fun () ->
          try Unix.fsync descriptor with Unix.Unix_error ((Unix.EINVAL | Unix.EBADF | Unix.EOPNOTSUPP), _, _) -> ())

let terminating = [Sys.sigint; Sys.sigterm; Sys.sighup]

(* Run [action] with [cleanup] performed when the process is asked to stop
   by a signal that nobody else handles, after which the signal takes its
   default effect. *)
let cleaning_up_on_termination cleanup action =
  let installed = List.filter_map (fun signal ->
      let handler _ = cleanup (); Sys.set_signal signal Sys.Signal_default; Unix.kill (Unix.getpid ()) signal in
      match Sys.signal signal (Sys.Signal_handle handler) with
      | Sys.Signal_default -> Some signal
      | (Sys.Signal_ignore | Sys.Signal_handle _) as previous -> Sys.set_signal signal previous; None) terminating in
  Fun.protect ~finally:(fun () -> List.iter (fun signal -> Sys.set_signal signal Sys.Signal_default) installed) action

let publish_external ?control ~output ~targets ~validate () =
  let control = Search_control.resolve control in
  let stage = ref None and published = ref false in
  let discard () = match !stage with Some path when not !published -> File_tree.remove path | _ -> () in
  Fun.protect ~finally:discard @@ fun () ->
  cleaning_up_on_termination discard @@ fun () ->
  try
    if List.is_empty targets || List.exists (fun (_, generation) -> not (Generation.successful generation)) targets then
      refuse Problem.Publication "publication requires every requested target and root to succeed";
    let target_names = List.map fst targets in
    if List.length target_names <> List.length (List.sort_uniq String.compare (List.map String.lowercase_ascii target_names)) then
      refuse Problem.Publication "duplicate target publication names";
    List.iter (fun name -> if not (Layout.portable_path name) || String.contains name '/' || String.length name > 100 then
        refuse Problem.Publication "target publication names must be single portable path components") target_names;
    let parent = Unix.realpath (Filename.dirname output) and basename = Filename.basename output in
    if basename = "" || basename = "." || basename = ".." then refuse Problem.Publication "invalid generation output path";
    let output = Filename.concat parent basename in
    if File_tree.exists output then refuse Problem.OutputExists ("output already exists: " ^ output);
    let artifacts = List.concat_map (fun (name, generation) ->
        let candidate = Internal_error.expected "generation.Generation.candidate" generation.Generation.candidate in
        if not (List.exists (fun artifact -> artifact.Native.role = Native.Source) candidate.artifacts) then
          refuse Problem.ArtifactEmpty ("target has no source artifact: " ^ name);
        List.map (fun (artifact : Native.artifact) -> {artifact with path = name ^ "/" ^ artifact.path}) candidate.artifacts) targets in
    let files = Hashtbl.create 64 and spellings = Hashtbl.create 64 and total = ref 0 in
    List.iter (fun (artifact : Native.artifact) ->
        Search_control.step control;
        let parts = String.split_on_char '/' artifact.path in
        if not (Layout.portable_path artifact.path) || String.length artifact.path > 1200
          || List.exists (fun part -> String.starts_with ~prefix:".graded-" part || String.lowercase_ascii part = "graded-manifest.json") parts then
          refuse Problem.ArtifactPath ("invalid or reserved artifact path " ^ artifact.path);
        let key = String.lowercase_ascii artifact.path in
        if Hashtbl.mem files key then refuse Problem.ArtifactCollision ("duplicate or case-colliding artifact " ^ artifact.path);
        Hashtbl.add files key ();
        let rec spelling prefix = function
          | [] -> ()
          | part :: rest ->
              let path = if prefix = "" then part else prefix ^ "/" ^ part in
              let key = String.lowercase_ascii path in
              (match Hashtbl.find_opt spellings key with
               | Some previous when previous <> path -> refuse Problem.ArtifactCollision ("case-colliding artifact path components: " ^ previous ^ " and " ^ path)
               | _ -> Hashtbl.replace spellings key path);
              spelling path rest in
        spelling "" parts;
        if String.length artifact.contents > 64 * 1024 * 1024 - !total then
          refuse Problem.ArtifactLimit "generation exceeds the 64 MiB source artifact limit";
        total := !total + String.length artifact.contents) artifacts;
    List.iter (fun (artifact : Native.artifact) ->
        let rec ancestors path =
          let parent = Filename.dirname path in
          if parent <> "." then begin
            if Hashtbl.mem files (String.lowercase_ascii parent) then
              refuse Problem.ArtifactCollision ("artifact is also a parent directory: " ^ parent);
            ancestors parent
          end in ancestors artifact.path) artifacts;
    sweep parent;
    let pending = staging_prefix ^ string_of_int (Unix.getpid ()) ^ "-" in
    let path = Filename.temp_file ~temp_dir:parent pending "" in
    Sys.remove path; Unix.mkdir path 0o700; stage := Some path;
    let rec directory path = if not (File_tree.exists path) then (directory (Filename.dirname path); Unix.mkdir path 0o700) in
    let write relative contents =
      Search_control.step control;
      let file = Filename.concat path relative in
      directory (Filename.dirname file);
      let descriptor = Unix.openfile file [Unix.O_WRONLY; Unix.O_CREAT; Unix.O_EXCL] 0o600 in
      let channel = Unix.out_channel_of_descr descriptor in
      Fun.protect ~finally:(fun () -> close_out_noerr channel) (fun () ->
          output_string channel contents; flush channel; Unix.fsync descriptor) in
    List.iter (fun artifact -> write artifact.Native.path artifact.contents) artifacts;
    List.iter (fun name -> Unix.mkdir (Filename.concat path (name ^ "/.graded-build")) 0o700) target_names;
    let validation = match validate ~directory:path with Ok metadata -> metadata | Error problems -> raise (Refused problems) in
    List.iter (fun name -> File_tree.remove (Filename.concat path (name ^ "/.graded-build"))) target_names;
    let rec inventory relative =
      Search_control.step control;
      let file = if relative = "" then path else Filename.concat path relative in
      (* Only a directory or a regular file is recorded. *)
      match[@warning "-4"] (Unix.lstat file).st_kind with
      | Unix.S_DIR ->
          Array.iter (fun name -> inventory (if relative = "" then name else relative ^ "/" ^ name)) (Sys.readdir file);
          synchronise file
      | Unix.S_REG when Hashtbl.mem files (String.lowercase_ascii relative) -> ()
      | _ -> refuse Problem.ArtifactChanged ("unrecorded or nonregular output appeared during validation: " ^ relative) in
    inventory "";
    let records = List.map (fun (artifact : Native.artifact) ->
        Search_control.step control;
        let file = Filename.concat path artifact.path in
        if (Unix.lstat file).st_kind <> Unix.S_REG then refuse Problem.ArtifactChanged ("artifact is no longer a regular file: " ^ artifact.path);
        if (Unix.stat file).st_size <> String.length artifact.contents then
          refuse Problem.ArtifactChanged ("artifact size changed during native validation: " ^ artifact.path);
        let actual = In_channel.with_open_bin file In_channel.input_all in
        if not (String.equal actual artifact.contents) then
          refuse Problem.ArtifactChanged ("artifact bytes changed during native validation: " ^ artifact.path);
        J.Object ["path", J.String artifact.path; "role", J.String (Native.role_name artifact.role);
          "bytes", J.integer (String.length actual); "digest", J.String (digest actual)]) artifacts in
    let manifest = J.Object ["schema", J.integer 1; "mode", J.String "external-contract";
      "certified", J.Bool false; "nativeModelChecked", J.Bool false; "serializedBytesChecked", J.Bool false;
      "candidateBytesCompared", J.Bool true;
      "digestAlgorithm", J.String "BLAKE2b-256";
      "targets", J.Array (List.map (fun (name, generation) -> J.Object ["name", J.String name; "generation", Generation.json generation]) targets);
      "artifacts", J.Array records; "validation", validation] in
    write "graded-manifest.json" (J.encode ~max_bytes:(64 * 1024 * 1024) manifest ^ "\n");
    Search_control.poll control;
    (* The generation leaves the form a sweep removes, and then a signal
       between the link and the record of it would remove the directory that
       the link names. *)
    let suffix = let name = Filename.basename path in
      String.sub name (String.length pending) (String.length name - String.length pending) in
    let generation = Filename.concat parent (generation_prefix ^ suffix) in
    if File_tree.exists generation then refuse Problem.PublicationIo ("generation already exists: " ^ generation);
    let blocked = Unix.sigprocmask Unix.SIG_BLOCK terminating in
    Fun.protect ~finally:(fun () -> ignore (Unix.sigprocmask Unix.SIG_SETMASK blocked)) (fun () ->
        Unix.rename path generation;
        stage := Some generation;
        Unix.symlink (Filename.basename generation) output;
        published := true);
    synchronise parent;
    Ok {path = output; storage = generation; manifest}
  with
  | Refused problems -> Error problems
  | Unix.Unix_error (error, operation, path) -> Error [Problem.make Problem.PublicationIo
      (operation ^ " " ^ path ^ ": " ^ Unix.error_message error)]
  | Sys_error message -> Error [Problem.make Problem.PublicationIo message]
