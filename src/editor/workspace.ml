[@@@warning "+4"]

(** Import resolution uses an explicit root and never depends on OCaml opens
    or the process working directory. *)
open Graded

type t = {
  root : string;
  (** The root as configured, made absolute: the paths of its theories' URIs,
      as an editor that opened it there spells them. *)
  physical : string;  (** The root with every symbolic link resolved, to tell what lies beneath it. *)
  libraries : libraries option;  (** The libraries this root's library is resolved with, if it is one. *)
}

and libraries = {
  current : string;  (** The library whose root this is. *)
  view : view Atomic.t;  (** The libraries as last resolved, which an applied edit may change. *)
}

and view = {
  roots : (string * t) list;  (** Each resolved library's own root, by name, this one's among them. *)
  owner : Theory_name.t -> string option;  (** The library owning a theory, if any. *)
  writable : string list;  (** The libraries whose files may be written here, the current one among them. *)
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

let describe error = String.uncapitalize_ascii (Unix.error_message error)

let create root =
  let configured = absolute root in
  let physical = try Unix.realpath configured with Unix.Unix_error (error, _, _) ->
    invalid_arg (Printf.sprintf "the theory root %s cannot be opened: %s" root (describe error)) in
  if not (Sys.is_directory physical) then invalid_arg (Printf.sprintf "the theory root %s is not a directory" root);
  {root = configured; physical; libraries = None}

(* A root that an edit is about to create: its physical path is that of its
   nearest existing ancestor, with the missing components after it. *)
let planned root =
  let configured = absolute root in
  let rec resolve path missing =
    match Unix.realpath path with
    | physical ->
        if not (Sys.is_directory physical) then invalid_arg (Printf.sprintf "the theory root %s is not a directory" root);
        List.fold_left Filename.concat physical missing
    | exception Unix.Unix_error (Unix.ENOENT, _, _) when Filename.dirname path <> path ->
        resolve (Filename.dirname path) (Filename.basename path :: missing)
    | exception Unix.Unix_error (error, _, _) ->
        invalid_arg (Printf.sprintf "the theory root %s cannot be opened: %s" root (describe error)) in
  {root = configured; physical = resolve configured []; libraries = None}

let view_of ~current ~roots ~owner ~writable =
  if not (List.mem_assoc current roots) then invalid_arg ("the library " ^ current ^ " is not among the resolved libraries");
  {roots = List.map (fun (name, root) -> name, {root with libraries = None}) roots; owner;
   writable = current :: List.filter (fun name -> name <> current) writable}

let with_libraries ?(writable = []) workspace ~current ~roots ~owner =
  {workspace with libraries = Some {current; view = Atomic.make (view_of ~current ~roots ~owner ~writable)}}

let set_libraries ?(writable = []) workspace ~roots ~owner = match workspace.libraries with
  | None -> invalid_arg "the workspace was not made with libraries"
  | Some libraries -> Atomic.set libraries.view (view_of ~current:libraries.current ~roots ~owner ~writable)

let view workspace = Option.map (fun libraries -> Atomic.get libraries.view) workspace.libraries

let root workspace = workspace.root

let library workspace = Option.map (fun libraries -> libraries.current) workspace.libraries

let library_roots workspace = match view workspace with
  | None -> []
  | Some view -> List.map (fun (name, root) -> name, root.root) view.roots

let library_owner workspace name = Option.bind (view workspace) (fun view -> view.owner name)

let writable_libraries workspace = match view workspace with
  | None -> []
  | Some view -> view.writable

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
let naming_rule workspace = match workspace.libraries with
  | None ->
      Printf.sprintf "A theory's name is its path beneath the theory root %s: Demo/Example.grd is the theory Demo.Example."
        workspace.root
  | Some libraries ->
      Printf.sprintf "A theory's name is its path beneath the root of the library that owns it, here %s for the library %s \
                      and the roots of the libraries it requires: Demo/Example.grd is the theory Demo.Example."
        workspace.root libraries.current

let refuse workspace reason = invalid_arg (reason ^ " " ^ naming_rule workspace)

let beneath root path =
  let prefix = if root.physical = "/" then "/" else root.physical ^ "/" in
  String.starts_with ~prefix path

(* The library roots a physical path lies beneath, the deepest first, each
   with its library's name; a root without libraries is its only root. *)
let containing workspace path =
  let roots = match view workspace with
    | None -> [None, workspace]
    | Some view -> List.map (fun (name, root) -> Some name, root) view.roots in
  List.filter (fun (_, root) -> beneath root path) roots
  |> List.stable_sort (fun (_, a) (_, b) -> Int.compare (String.length b.physical) (String.length a.physical))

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
  let library, root = match containing workspace path, workspace.libraries with
    | found :: _, _ -> found
    | [], None -> refuse workspace "This file is outside the theory root, so it has no theory name."
    | [], Some _ -> refuse workspace "This file is outside the root of this library and of every library it requires, so it has no theory name." in
  if not (String.ends_with ~suffix:".grd" path) then
    refuse workspace "Theory files use the .grd extension.";
  let prefix = if root.physical = "/" then "/" else root.physical ^ "/" in
  let relative = String.sub path (String.length prefix) (String.length path - String.length prefix - 4) in
  let components = String.split_on_char '/' relative in
  let valid component = try ignore (Theory_name.namespace (Theory_name.make [component])); true with Refusal.Refused _ -> false in
  match List.find_opt (fun component -> not (valid component)) components with
  | Some component ->
      refuse workspace (Printf.sprintf "\"%s\" cannot be part of a theory name: each directory and file name must \
                                        start with an uppercase letter and contain only letters, digits, _ and '." component)
  | None ->
      let name = Theory_name.namespace (Theory_name.make components) in
      match library, view workspace with
      | None, _ | _, None -> name
      | Some library, Some view ->
          match view.owner name with
          | Some owner when String.equal owner library -> name
          | Some owner ->
              refuse workspace (Printf.sprintf "This file lies beneath the root of the library %s, but the theory %s \
                                                belongs to the library %s, whose root holds its file."
                                  library (Theory_name.to_string name) owner)
          | None ->
              refuse workspace (Printf.sprintf "This file lies beneath the root of the library %s, but no library owns \
                                                the theory %s: its namespace is missing from the library's library.json."
                                  library (Theory_name.to_string name))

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
            if Buffer.length buffer > limit - count then Refusal.refuse "the theory source is larger than the document byte limit";
            Buffer.add_subbytes buffer chunk 0 count;
            read ()) in
        read ();
        Buffer.contents buffer) in
    Ok (disk_source path text)
  with
  | Sys_error message -> Error message
  | Refusal.Refused {reason = message; _} | Invalid_argument message -> Error (path ^ ": " ^ message)

let path workspace name =
  let beneath root = Ok (Filename.concat root.root (String.concat Filename.dir_sep (Theory_name.components name) ^ ".grd")) in
  match view workspace with
  | None -> beneath workspace
  | Some view ->
      match view.owner name with
      | Some owner -> beneath (List.assoc owner view.roots)
      | None ->
          Error (Printf.sprintf "no library owns the theory %s: the libraries searched are %s" (Theory_name.to_string name)
                   (String.concat ", " (List.map fst view.roots)))

let read workspace name = Result.bind (path workspace name) read_path

let writable workspace name = match workspace.libraries with
  | None -> Ok ()
  | Some libraries ->
      let view = Atomic.get libraries.view in
      match view.owner name with
      | Some owner when List.mem owner view.writable -> Ok ()
      | Some owner ->
          Error (Printf.sprintf "the theory %s belongs to the library %s, not %s: the files of the other libraries are \
                                 read but not changed here; change them from a workspace whose root is %s, or one that \
                                 names %s writable"
                   (Theory_name.to_string name) owner (String.concat " or " view.writable)
                   (List.assoc owner view.roots).root owner)
      | None ->
          Error (Printf.sprintf "no library owns the theory %s, so the library %s cannot hold it: add its namespace to \
                                 the library's library.json" (Theory_name.to_string name) libraries.current)

let readable workspace name = Result.is_ok (read workspace name)

let digest text = Digest.BLAKE256.to_hex (Digest.BLAKE256.string text)

let state_directory workspace name =
  let directory parent name =
    let path = Filename.concat parent name in
    (try Unix.mkdir path 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
    let stat = Unix.lstat path in
    if stat.st_kind <> Unix.S_DIR || stat.st_uid <> Unix.getuid () then
      Refusal.refuse (path ^ " must be a directory owned by the current user, not a symlink");
    path in
  directory (directory workspace.physical ".graded") name

let create_parents workspace path =
  let outside () = Refusal.refuse (path ^ ": the destination is outside the theory root") in
  (* Only the components below the nearest existing ancestor, which the path
     spells out, are created; the directory they make must lie beneath the
     root, or with libraries beneath the root of a library written here,
     which may be one an edit is about to create. A library read but not
     written here keeps its root unchanged, even one nested beneath the root. *)
  let rec split directory missing =
    if Sys.file_exists directory then directory, missing
    else
      let parent = Filename.dirname directory in
      if parent = directory then outside ();
      split parent (Filename.basename directory :: missing) in
  let existing, missing = split (Filename.dirname path) [] in
  let existing = Unix.realpath existing in
  if List.exists (fun component -> component = "" || component = "." || component = "..") missing then outside ();
  let target = List.fold_left Filename.concat existing missing in
  (match containing workspace (Filename.concat target "_") with
   | (Some library, _) :: _ when not (List.mem library (writable_libraries workspace)) ->
       Refusal.refuse (Printf.sprintf "%s: the destination is in the root of the library %s, whose files are read but \
                                       not changed here" path library)
   | _ :: _ -> ()
   | [] -> outside ());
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

let remove_empty_parents workspace path =
  let roots = workspace :: Option.fold ~none:[] ~some:(fun view -> List.map snd view.roots) (view workspace) in
  (* A directory is removed only when it is a directory itself, not a link
     to one, is no library's root, and lies strictly beneath an innermost
     root that is written here, the predicate {!create_parents} writes by;
     [rmdir] removes it only when it holds no entry at all, so one holding
     dotfiles or any other file remains, as does one an entry appeared in
     meanwhile. *)
  let within physical =
    not (List.exists (fun root -> String.equal root.physical physical) roots)
    && match containing workspace physical with
    | (Some library, _) :: _ -> List.mem library (writable_libraries workspace)
    | (None, _) :: _ -> true
    | [] -> false in
  let removable directory =
    match[@warning "-4"] Unix.lstat directory with
    | {Unix.st_kind = Unix.S_DIR; _} ->
        (match Unix.realpath directory with
         | physical -> within physical
         | exception Unix.Unix_error _ -> false)
    | _ | exception Unix.Unix_error _ -> false in
  (* Ancestors an earlier removal already took are passed over, so that a
     retried cleanup resumes where the earlier one stopped. *)
  let rec existing directory =
    let parent = Filename.dirname directory in
    if Sys.file_exists directory || parent = directory then directory else existing parent in
  let rec remove removed directory =
    if removable directory && (match Unix.rmdir directory with () -> true | exception Unix.Unix_error _ -> false)
    then remove (directory :: removed) (Filename.dirname directory)
    else List.rev removed, directory in
  remove [] (existing (Filename.dirname path))
