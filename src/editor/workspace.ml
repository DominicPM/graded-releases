[@@@warning "+4"]

(** Import resolution uses an explicit root and never depends on OCaml opens
    or the process working directory. *)
open Graded

type t = {
  root : string;
  (** The root as configured, made absolute: the paths of its theories' URIs,
      as an editor that opened it there spells them. *)
  physical : string;  (** The root with every symbolic link resolved, to tell what lies beneath it. *)
}

(* An absolute path without [.] or [..] components, as a path is resolved
   from the working directory without consulting the file system. *)
let absolute path =
  let path = if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path in
  let components = List.fold_left (fun kept component -> match component, kept with
      | ("" | "."), _ -> kept
      | "..", _ :: rest -> rest
      | "..", [] -> []
      | component, _ -> component :: kept) [] (String.split_on_char '/' path) in
  "/" ^ String.concat "/" (List.rev components)

let create root =
  let describe error = String.uncapitalize_ascii (Unix.error_message error) in
  let configured = absolute root in
  let physical = try Unix.realpath configured with Unix.Unix_error (error, _, _) ->
    invalid_arg (Printf.sprintf "the theory root %s cannot be opened: %s" root (describe error)) in
  if not (Sys.is_directory physical) then invalid_arg (Printf.sprintf "the theory root %s is not a directory" root);
  {root = configured; physical}

let root workspace = workspace.root

let uri_of_path path =
  let buffer = Buffer.create (String.length path + 16) in
  Buffer.add_string buffer "file://";
  String.iter (function
      | ('a'..'z' | 'A'..'Z' | '0'..'9' | '/' | '-' | '_' | '.' | '~') as c -> Buffer.add_char buffer c
      | c -> Buffer.add_string buffer (Printf.sprintf "%%%02X" (Char.code c))) path;
  Buffer.contents buffer

(* The one percent-decoder: every escape must be complete and hexadecimal. *)
let percent_decode encoded =
  let buffer = Buffer.create (String.length encoded) in
  let hex = function
    | '0'..'9' as c -> Char.code c - Char.code '0'
    | 'A'..'F' as c -> 10 + Char.code c - Char.code 'A'
    | 'a'..'f' as c -> 10 + Char.code c - Char.code 'a'
    | _ -> invalid_arg "invalid URI escape" in
  let index = ref 0 in
  while !index < String.length encoded do
    if encoded.[!index] = '%' then (
      if !index + 2 >= String.length encoded then invalid_arg "truncated URI escape";
      Buffer.add_char buffer (Char.chr ((hex encoded.[!index + 1] lsl 4) lor hex encoded.[!index + 2]));
      index := !index + 3)
    else (Buffer.add_char buffer encoded.[!index]; incr index)
  done;
  Buffer.contents buffer

let path_of_uri uri =
  if not (String.starts_with ~prefix:"file:///" uri) then invalid_arg "expected a local file URI";
  let encoded = String.sub uri 7 (String.length uri - 7) in
  if String.exists (fun c -> c = '?' || c = '#' || c = '\000' || c = '\\') encoded then invalid_arg "invalid file URI";
  (* Each component is decoded alone, so an escape cannot introduce a separator. *)
  String.split_on_char '/' encoded |> List.map (fun component ->
      let decoded = percent_decode component in
      if String.exists (fun c -> c = '/' || c = '\\' || c = '\000') decoded then invalid_arg "invalid escaped path separator";
      decoded) |> String.concat "/"

let display uri = try path_of_uri uri with Invalid_argument _ -> uri

let file name = String.concat "/" (Theory_name.components name) ^ ".grd"

(* Every refusal states the naming rule, so an editor can show it on the
   document that cannot be checked. *)
let naming_rule workspace =
  Printf.sprintf "A theory's name is its path beneath the theory root %s: Demo/Example.grd is the theory Demo.Example."
    workspace.root

let refuse workspace reason = invalid_arg (reason ^ " " ^ naming_rule workspace)

let name_of_uri workspace uri =
  let path = try path_of_uri uri with Invalid_argument reason ->
    refuse workspace ("This document cannot be checked because its location is not a local file path (" ^ reason ^ ").") in
  if List.exists (fun component -> component = "." || component = "..") (String.split_on_char '/' path) then
    refuse workspace "This document cannot be checked because its path contains \".\" or \"..\" components.";
  (* macOS exposes /var through /private/var; an editor may use either URI.
     Resolve existing ancestors while allowing a new, unsaved theory file. *)
  let rec physical path =
    try Unix.realpath path with
    | Unix.Unix_error (Unix.ENOENT, _, _) ->
        let parent = Filename.dirname path in
        if parent = path then refuse workspace "This document cannot be checked because its path cannot be resolved.";
        Filename.concat (physical parent) (Filename.basename path)
    | Unix.Unix_error (error, _, _) ->
        refuse workspace ("This document cannot be checked because its path cannot be resolved: "
                          ^ String.uncapitalize_ascii (Unix.error_message error) ^ ".") in
  let path = physical path in
  let prefix = if workspace.physical = "/" then "/" else workspace.physical ^ "/" in
  if not (String.starts_with ~prefix path) then
    refuse workspace "This file is outside the theory root, so it has no theory name.";
  if not (String.ends_with ~suffix:".grd" path) then
    refuse workspace "Theory files use the .grd extension.";
  let relative = String.sub path (String.length prefix) (String.length path - String.length prefix - 4) in
  let components = String.split_on_char '/' relative in
  let valid component = try ignore (Theory_name.namespace (Theory_name.make [component])); true with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> false in
  match List.find_opt (fun component -> not (valid component)) components with
  | Some component ->
      refuse workspace (Printf.sprintf "\"%s\" cannot be part of a theory name: each directory and file name must \
                                        start with an uppercase letter and contain only letters, digits, _ and '." component)
  | None -> Theory_name.namespace (Theory_name.make components)

let relative workspace uri = try file (name_of_uri workspace uri) with Invalid_argument _ -> display uri

(* Reads still verify exact file bytes. Interning the immutable snapshot
   shares source text and line indexes across concurrent request captures. *)
let source_lock = Mutex.create ()
let disk_sources : (string, Source.t Weak.t) Hashtbl.t = Hashtbl.create 256

let disk_source path text =
  let previous () = Option.bind (Hashtbl.find_opt disk_sources path) (fun weak -> Weak.get weak 0) in
  let known = Mutex.protect source_lock previous in
  match known with
  | Some source when Source.text source = text -> source
  | _ ->
      let source = Source.make ~uri:(uri_of_path path) ~version:0 text in
      Mutex.protect source_lock (fun () ->
          match previous () with
          | Some source when Source.text source = text -> source
          | _ ->
              if Hashtbl.length disk_sources >= 16384 then (
                Hashtbl.filter_map_inplace (fun _ weak -> if Weak.check weak 0 then Some weak else None) disk_sources;
                if Hashtbl.length disk_sources >= 16384 then Hashtbl.reset disk_sources);
              let weak = Weak.create 1 in Weak.set weak 0 (Some source);
              Hashtbl.replace disk_sources path weak;
              source)

let read_path path =
  try
    let channel = open_in_bin path in
    let text = Fun.protect ~finally:(fun () -> close_in_noerr channel) (fun () ->
        let limit = Document_engine.default_limits.max_document_bytes in
        let buffer = Buffer.create 4096 in
        let chunk = Bytes.create 4096 in
        let rec read () =
          let count = input channel chunk 0 (Bytes.length chunk) in
          if count > 0 then (
            if Buffer.length buffer > limit - count then failwith "the theory source is larger than the document byte limit";
            Buffer.add_subbytes buffer chunk 0 count;
            read ()) in
        read ();
        Buffer.contents buffer) in
    Ok (disk_source path text)
  with
  | Sys_error message -> Error message
  | Failure message | Kernel.Refused message | Refusal.Refused message | Invalid_argument message -> Error (path ^ ": " ^ message)

let read workspace name =
  read_path (Filename.concat workspace.root (String.concat Filename.dir_sep (Theory_name.components name) ^ ".grd"))

let readable workspace name = Result.is_ok (read workspace name)

let digest text = Digest.BLAKE256.to_hex (Digest.BLAKE256.string text)

let state_directory workspace name =
  let directory parent name =
    let path = Filename.concat parent name in
    (try Unix.mkdir path 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
    let stat = Unix.lstat path in
    if stat.st_kind <> Unix.S_DIR || stat.st_uid <> Unix.getuid () then
      failwith (path ^ " must be a directory owned by the current user, not a symlink");
    path in
  directory (directory workspace.physical ".graded") name

let create_parents workspace path =
  let prefix = if workspace.physical = "/" then "/" else workspace.physical ^ "/" in
  let inside physical = physical = workspace.physical || String.starts_with ~prefix physical in
  let outside () = failwith (path ^ ": the destination is outside the theory root") in
  (* The nearest existing ancestor must resolve beneath the root; only the
     components below it, which the path spells out, are created. *)
  let rec split directory missing =
    if Sys.file_exists directory then directory, missing
    else
      let parent = Filename.dirname directory in
      if parent = directory then outside ();
      split parent (Filename.basename directory :: missing) in
  let existing, missing = split (Filename.dirname path) [] in
  let existing = Unix.realpath existing in
  if not (inside existing) then outside ();
  if List.exists (fun component -> component = "" || component = "." || component = "..") missing then outside ();
  let created = ref [] in
  try
    ignore (List.fold_left (fun parent component ->
        let directory = Filename.concat parent component in
        Unix.mkdir directory 0o755;
        created := directory :: !created;
        directory) existing missing);
    List.rev !created
  with exn ->
    List.iter (fun directory -> try Unix.rmdir directory with Unix.Unix_error _ -> ()) !created;
    raise exn
