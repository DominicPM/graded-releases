[@@@warning "+4"]

open Graded
module File_tree = Graded_host.File_tree
module J = Graded_wire.Json
type t = {path : string; storage : string; manifest : J.t}
exception Refused of Problem.t list
let refuse code message = raise (Refused [Problem.make code message])
let digest text = Digest.BLAKE256.to_hex (Digest.BLAKE256.string text)
let publish_external ?control ~output ~targets ~validate () =
  let control = Search_control.resolve control in
  let stage = ref None and published = ref false in
  Fun.protect ~finally:(fun () -> match !stage with Some path when not !published -> File_tree.remove path | _ -> ()) @@ fun () ->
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
        let candidate = Option.get generation.Generation.candidate in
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
    let path = Filename.temp_file ~temp_dir:parent ".graded-generation-" "" in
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
      | Unix.S_DIR -> Array.iter (fun name -> inventory (if relative = "" then name else relative ^ "/" ^ name)) (Sys.readdir file)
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
    Unix.symlink (Filename.basename path) output;
    published := true;
    Ok {path = output; storage = path; manifest}
  with
  | Refused problems -> Error problems
  | Unix.Unix_error (error, operation, path) -> Error [Problem.make Problem.PublicationIo
      (operation ^ " " ^ path ^ ": " ^ Unix.error_message error)]
  | Sys_error message -> Error [Problem.make Problem.PublicationIo message]
