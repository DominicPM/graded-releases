[@@@warning "+4"]

(** The importers of each theory beneath a root, for checking proposed edits;
    see the interface. *)
open Graded

type entry = {
  digest : string;
  stamp : Research_observation.stamp option;  (** [None] for a text indexed without its file's status. *)
  imports : string list;
  links : string list;  (** The theories its documentation's [theory@] links name. *)
  mutable imports_only : bool option;
}
(* What a directory held when it was last listed: its theory files, by
   name, and its subdirectories, by name and identity. Listing a directory
   again is needed only once its own status changes, since adding, removing
   or renaming an entry changes it, whereas a file's content does not. *)
type listing = { stamp : Research_observation.stamp; files : string list; directories : (string * (int * int)) list }

(* [directories] is guarded by [scan], which every walk holds. *)
type t = { lock : Mutex.t; scan : Mutex.t; files : (string, entry) Hashtbl.t;
           directories : (string, listing) Hashtbl.t }

let create () = {lock = Mutex.create (); scan = Mutex.create (); files = Hashtbl.create 256;
                 directories = Hashtbl.create 64}

(* A theory file that changed or vanished while it was being read: a race
   with another writer, which scanning again usually resolves. *)
exception Changed of string

(* Open without blocking on a replaced FIFO, and verify that the opened file
   is still the regular file the index is meant to inspect, reached through
   any symbolic links as the loader reaches it. *)
let read_theory ~poll path =
  let expected = Unix.stat path in
  let fd = Unix.openfile path [Unix.O_RDONLY; Unix.O_NONBLOCK; Unix.O_CLOEXEC] 0 in
  let channel = Unix.in_channel_of_descr fd in
  Fun.protect ~finally:(fun () -> close_in_noerr channel) (fun () ->
      let actual = Unix.fstat fd in
      if expected.st_kind <> Unix.S_REG || actual.st_kind <> Unix.S_REG ||
         expected.st_dev <> actual.st_dev || expected.st_ino <> actual.st_ino then raise (Changed path);
      let limit = Document_engine.default_limits.max_document_bytes in
      let buffer = Buffer.create 4096 and chunk = Bytes.create 4096 in
      let rec read () =
        poll ();
        let count = input channel chunk 0 (Bytes.length chunk) in
        if count > 0 then (
          if Buffer.length buffer > limit - count then
            raise (Sys_error (path ^ ": theory exceeds the document byte limit"));
          Buffer.add_subbytes buffer chunk 0 count;
          read ()) in
      read (); Buffer.contents buffer)

(* The theories a file names after [import], joining a dotted path's
   tokens, and those its documentation links to. *)
let imports_of ~poll path text =
  let source = try Source.make ~uri:(Workspace.uri_of_path path) ~version:0 text
    with Refusal.Refused {reason; _} -> Tool_failure.fail Commit_import_index ("cannot index imports in " ^ path ^ ": " ^ reason) in
  let tokens = try Lexer.scan_theory ~cancelled:(fun () -> poll (); false) (Source.whole source)
    with Lexer.Error _ -> Tool_failure.fail Commit_import_index ("cannot index imports in malformed theory: " ^ path) in
  poll ();
  let count = Array.length tokens in
  let rec path index stop parts =
    if index + 1 < count then
      (* Only a dotted name continues. *)
      match[@warning "-4"] tokens.(index).kind, tokens.(index + 1).kind with
      | Lexer.Symbol ".", Lexer.Name part when tokens.(index).range.start = stop
                                            && tokens.(index + 1).range.start = tokens.(index).range.stop ->
          path (index + 2) tokens.(index + 1).range.stop (part :: parts)
      | _ -> String.concat "." (List.rev parts)
    else String.concat "." (List.rev parts) in
  List.filter_map (fun index ->
      (* Only an import with a name is a dependency. *)
      match[@warning "-4"] tokens.(index).kind, (if index + 1 < count then Some tokens.(index + 1).kind else None) with
      | Lexer.Name "import", Some (Lexer.Name first) -> Some (path (index + 2) tokens.(index + 1).range.stop [first])
      | _ -> None) (List.init count Fun.id),
  Documentation.theory_links tokens

let[@warning "-4"] missing = function Unix.ENOENT | Unix.ENOTDIR -> true | _ -> false
let removed = function Unix.Unix_error (error, _, _) -> missing error | _ -> false

(* An entry that cannot be reached: removed, a dangling link or a cycle of
   links. *)
let[@warning "-4"] unreachable = function
  | Unix.Unix_error (Unix.ELOOP, _, _) -> true
  | error -> removed error

(* The theory files and subdirectories a directory holds, following links,
   listed again only when its status has changed since the last listing. A
   directory holding a symbolic link is listed every time, since retargeting
   the link's target changes no status of this directory. *)
let list cache ~poll directory (status : Unix.stats) =
  match Hashtbl.find_opt cache.directories directory with
  | Some listing when Research_observation.unchanged listing.stamp status -> listing
  | Some _ | None ->
      let observed = Unix.gettimeofday () in
      let entries = Sys.readdir directory in
      let linked = ref false and files = ref [] and directories = ref [] in
      Array.iter (fun entry ->
          poll ();
          if entry <> "" && entry.[0] <> '.' then (
            let path = Filename.concat directory entry in
            (* Only directories and theory files matter to the walk. *)
            match[@warning "-4"] Unix.lstat path with
            | exception error when unreachable error -> ()
            | {st_kind; _} ->
                if st_kind = Unix.S_LNK then linked := true;
                match[@warning "-4"] Unix.stat path with
                | {st_kind = Unix.S_DIR; st_dev; st_ino; _} -> directories := (entry, (st_dev, st_ino)) :: !directories
                | {st_kind = Unix.S_REG; _} when Filename.check_suffix entry ".grd" -> files := entry :: !files
                | _ -> ()
                | exception error when unreachable error -> ())) entries;
      let listing = {stamp = Research_observation.stamp ~observed status; files = !files; directories = !directories} in
      if !linked then Hashtbl.remove cache.directories directory else Hashtbl.replace cache.directories directory listing;
      listing

(* Every theory file beneath the root, by theory name, with its path. The
   walk follows symbolic links to files and directories, as the loader does
   when it reads a theory by its name, so a theory reached through a link
   is found under the name the link gives it; a directory link to one of
   the directories the walk is within is not followed again. A directory or
   entry removed while it is walked, or a dangling link, is left out. Called
   holding the scan lock; listings of directories not reached are dropped. *)
let theories cache ~poll roots =
  let found = ref [] and reached = Hashtbl.create 64 in
  let rec walk ~root ~keep directory components within status =
    poll ();
    match list cache ~poll directory status with
    | exception Sys_error _ when components <> [] && not (Sys.file_exists directory) -> ()
    | listing ->
        Hashtbl.replace reached directory ();
        List.iter (fun entry ->
            match Theory_name.namespace (Theory_name.make (components @ [Filename.chop_suffix entry ".grd"])) with
            | name when keep name -> found := (Theory_name.to_string name, (Filename.concat directory entry, root)) :: !found
            | _ -> ()
            | exception Graded.Refusal.Refused _ -> ()) listing.files;
        List.iter (fun (entry, identity) ->
            if not (List.mem identity within) then
              let path = Filename.concat directory entry in
              match Unix.stat path with
              | status -> walk ~root ~keep path (components @ [entry]) (identity :: within) status
              | exception error when unreachable error -> ()) listing.directories in
  (* A root an edit is yet to create holds nothing. *)
  List.iter (fun (root, keep) -> match Unix.stat root with
      | top -> walk ~root ~keep root [] [top.st_dev, top.st_ino] top
      | exception error when removed error -> ()) roots;
  Hashtbl.filter_map_inplace (fun directory listing -> if Hashtbl.mem reached directory then Some listing else None)
    cache.directories;
  (* A file is named once, by the first root that names it. *)
  let named = Hashtbl.create 1024 in
  List.filter (fun (theory, _) ->
      not (Hashtbl.mem named theory) && (Hashtbl.replace named theory (); true)) (List.rev !found)

(* Whether a file's theory only imports, judged from its parsed commands; a
   file that does not parse, or cannot be read, is taken to have commands. *)
let imports_only cache ~poll path =
  let known = Mutex.protect cache.lock (fun () ->
      Option.bind (Hashtbl.find_opt cache.files path) (fun entry -> entry.imports_only)) in
  match known with
  | Some known -> known
  | None ->
      let text = try read_theory ~poll path with error when unreachable error -> raise (Changed path) in
      let digest = Workspace.digest text in
      (* A file that is not valid UTF-8 imports nothing that can be read. *)
      let known = match Source.make ~uri:(Workspace.uri_of_path path) ~version:0 text with
        | exception Refusal.Refused _ -> false
        | source ->
            match Theory_syntax.parse ~cancelled:(fun () -> poll (); false) source with
            | Ok document -> Theory_syntax.imports_only document
            | Error _ -> false in
      Mutex.protect cache.lock (fun () ->
          match Hashtbl.find_opt cache.files path with
          | Some entry when entry.digest = digest -> entry.imports_only <- Some known
          | _ -> ());
      known

type dependant = { theory : Theory_name.t; imports_only : bool }

(* [files] gives the file each theory is read from, by device and inode, so
   that the names one file has through links are known to be one theory's. *)
type index = { paths : (string * string) list; roots : (string * string) list; importers : (string, string) Hashtbl.t;
               imported : (string, string list) Hashtbl.t;
               linkers : (string, string) Hashtbl.t; files : (string, int * int) Hashtbl.t }

(* One pass over the roots; a file changing while it is read raises Changed. *)
let scan cache ~poll roots =
  let located = theories cache ~poll roots in
  let files = List.map (fun (theory, (path, _)) -> theory, path) located in
  let imported = Hashtbl.create 256 in
  let prelude = Theory_name.to_string Namespace.prelude in
  let has_prelude = List.mem_assoc prelude files in
  let importers = Hashtbl.create 256 and linkers = Hashtbl.create 64 and identities = Hashtbl.create 256 in
  let present = List.filter_map (fun (theory, path) ->
      let observed = Unix.gettimeofday () in
      match Unix.stat path with
      | exception error when unreachable error -> None
      | status ->
          Hashtbl.replace identities theory (status.st_dev, status.st_ino);
          let previous = Mutex.protect cache.lock (fun () -> Hashtbl.find_opt cache.files path) in
          let imports = match previous with
            | Some {stamp = Some stamp; imports; links; _} when Research_observation.unchanged stamp status -> Some (imports, links)
            | _ ->
                match read_theory ~poll path with
                | exception error when unreachable error -> None
                | text ->
                    poll ();
                    let digest = Workspace.digest text in
                    let (imports, links), imports_only = match previous with
                      | Some entry when entry.digest = digest -> (entry.imports, entry.links), entry.imports_only
                      | _ -> imports_of ~poll path text, None in
                    let after = try Some (Unix.stat path) with Unix.Unix_error _ -> None in
                    if not (Option.fold ~none:false ~some:(Research_observation.same_status status) after) then
                      raise (Changed path);
                    Mutex.protect cache.lock (fun () ->
                        Hashtbl.replace cache.files path
                          {digest; stamp = Some (Research_observation.stamp ~observed status); imports; links; imports_only});
                    Some (imports, links) in
          Option.map (fun (imports, links) ->
              Hashtbl.replace imported theory imports;
              List.iter (fun linked -> Hashtbl.add linkers linked theory) links;
              let imports = if has_prelude && not (Namespace.in_prelude (Theory_name.of_string theory)) then prelude :: imports
                else imports in
              List.iter (fun imported -> Hashtbl.add importers imported theory) imports;
              theory, path) imports) files in
  let kept = Hashtbl.create (List.length present) in
  List.iter (fun (_, path) -> Hashtbl.replace kept path ()) present;
  Mutex.protect cache.lock (fun () ->
      Hashtbl.filter_map_inplace (fun path entry -> if Hashtbl.mem kept path then Some entry else None) cache.files);
  {paths = present; importers; imported; linkers; files = identities;
   roots = List.filter_map (fun (theory, (_, root)) ->
       if List.mem_assoc theory present then Some (theory, root) else None) located}

let protect_read action =
  let fail ?retryable message = Tool_failure.fail ?retryable Commit_import_index ("cannot index theory imports: " ^ message) in
  try action () with
  | Changed path -> fail ~retryable:true (path ^ " changed while it was read; retry")
  | Sys_error message -> fail message
  | Unix.Unix_error (error, operation, path) ->
      fail ~retryable:(missing error) (Printf.sprintf "%s %s: %s" operation path (Unix.error_message error))

let index ?(poll = fun () -> ()) cache ~roots = protect_read (fun () ->
  let rec acquire () =
    poll ();
    if not (Mutex.try_lock cache.scan) then (Unix.sleepf 0.01; acquire ()) in
  acquire ();
  Fun.protect ~finally:(fun () -> Mutex.unlock cache.scan) @@ fun () ->
  (* A writer racing the scan usually finishes before a second pass. *)
  try scan cache ~poll roots with Changed _ -> scan cache ~poll roots)

let named names = List.map Theory_name.to_string names

(* The other names, through links, of the files the named theories are read
   from: each is the same text loaded as another theory, which an edit to
   the file changes as much as the named one. *)
let aliases index named =
  let files = List.filter_map (Hashtbl.find_opt index.files) named in
  if files = [] then []
  else Hashtbl.fold (fun theory file found ->
      if List.mem file files && not (List.mem theory named) then theory :: found else found) index.files []

(* The theories related to the named ones, or to their aliases, by
   [related], excluding the named ones. *)
let related_to related index names =
  let named = named names in
  List.concat_map (Hashtbl.find_all related) (named @ aliases index named)
  |> List.filter (fun theory -> not (List.mem theory named))
  |> List.sort_uniq String.compare |> List.map Theory_name.of_string

let importers index names = related_to index.importers index names
let linkers index names = related_to index.linkers index names

let closure_names index names =
  let named = named names in
  let seen = Hashtbl.create 64 in
  let rec visit theory =
    List.iter (fun importer ->
        if not (Hashtbl.mem seen importer) && not (List.mem importer named) then (
          Hashtbl.replace seen importer (); visit importer)) (Hashtbl.find_all index.importers theory) in
  let aliases = aliases index named in
  List.iter (fun alias -> if not (Hashtbl.mem seen alias) then (Hashtbl.replace seen alias (); visit alias)) aliases;
  List.iter visit named;
  Hashtbl.fold (fun theory () found -> theory :: found) seen [] |> List.sort String.compare

let closure index names = List.map Theory_name.of_string (closure_names index names)

let imported index name = Option.value ~default:[] (Hashtbl.find_opt index.imported (Theory_name.to_string name))

let located index = List.map (fun (theory, root) -> Theory_name.of_string theory, root) index.roots

let find ?(poll = fun () -> ()) cache index names = protect_read (fun () ->
  let paths = Hashtbl.of_seq (List.to_seq index.paths) in
  List.map (fun theory ->
      {theory = Theory_name.of_string theory; imports_only = imports_only cache ~poll (Hashtbl.find paths theory)})
    (closure_names index names))

let imports cache ~path ~digest text =
  match Mutex.protect cache.lock (fun () -> Hashtbl.find_opt cache.files path) with
  | Some entry when entry.digest = digest -> Some entry.imports
  | previous ->
      match imports_of ~poll:(fun () -> ()) path text with
      | imports, links ->
          (* A text indexed without its status is reused by its digest alone,
             until a scan finds the file and stamps it. *)
          if Option.is_none previous then
            Mutex.protect cache.lock (fun () ->
                if not (Hashtbl.mem cache.files path) then
                  Hashtbl.replace cache.files path {digest; stamp = None; imports; links; imports_only = None});
          Some imports
      | exception Tool_failure.Failed _ -> None

let workspace_roots workspace =
  let physical root = try Unix.realpath root with Unix.Unix_error _ -> root in
  match Workspace.library_roots workspace, Workspace.library workspace with
  | [], _ | _, None -> [physical (Workspace.root workspace), fun _ -> true]
  | roots, Some current ->
      let own, others = List.partition (fun (library, _) -> String.equal library current) roots in
      List.map (fun (library, root) ->
          physical root, fun name -> Workspace.library_owner workspace name = Some library) (own @ others)
