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
type t = { lock : Mutex.t; scan : Mutex.t; files : (string, entry) Hashtbl.t }

let create () = {lock = Mutex.create (); scan = Mutex.create (); files = Hashtbl.create 256}

(* A theory file that changed or vanished while it was being read: a race
   with another writer, which scanning again usually resolves. *)
exception Changed of string

(* Open without blocking on a replaced FIFO, and verify that the opened file
   is still the regular, non-symlink entry the index is meant to inspect. *)
let read_theory ~poll path =
  let expected = Unix.lstat path in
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
    with Refusal.Refused reason -> Tool_failure.fail Commit_import_index ("cannot index imports in " ^ path ^ ": " ^ reason) in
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

(* Every theory file beneath the root, by theory name. A directory or entry
   removed while it is walked is left out. *)
let theories ~poll root =
  let found = ref [] in
  let rec walk directory components =
    poll ();
    let entries = match Sys.readdir directory with
      | entries -> entries
      | exception Sys_error _ when components <> [] && not (Sys.file_exists directory) -> [||] in
    Array.iter (fun entry ->
        poll ();
        if entry <> "" && entry.[0] <> '.' then (
          let path = Filename.concat directory entry in
          (* Only directories and regular files matter to the walk. *)
          match[@warning "-4"] (Unix.lstat path).st_kind with
          | Unix.S_DIR -> walk path (components @ [entry])
          | Unix.S_REG when Filename.check_suffix entry ".grd" ->
              (match Theory_name.namespace (Theory_name.make (components @ [Filename.chop_suffix entry ".grd"])) with
               | name -> found := (Theory_name.to_string name, path) :: !found
               | exception Graded.Refusal.Refused _ -> ())
          | _ -> ()
          | exception error when removed error -> ())) entries in
  walk root [];
  !found

(* Whether a file's theory only imports, judged from its parsed commands; a
   file that does not parse, or cannot be read, is taken to have commands. *)
let imports_only cache ~poll path =
  let known = Mutex.protect cache.lock (fun () ->
      Option.bind (Hashtbl.find_opt cache.files path) (fun entry -> entry.imports_only)) in
  match known with
  | Some known -> known
  | None ->
      let text = try read_theory ~poll path with error when removed error -> raise (Changed path) in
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

type index = { paths : (string * string) list; importers : (string, string) Hashtbl.t; linkers : (string, string) Hashtbl.t }

(* One pass over the root; a file changing while it is read raises Changed. *)
let scan cache ~poll root =
  let files = theories ~poll root in
  let prelude = Theory_name.to_string Namespace.prelude in
  let has_prelude = List.mem_assoc prelude files in
  let importers = Hashtbl.create 256 and linkers = Hashtbl.create 64 in
  let present = List.filter_map (fun (theory, path) ->
      let observed = Unix.gettimeofday () in
      match Unix.lstat path with
      | exception error when removed error -> None
      | status ->
          let previous = Mutex.protect cache.lock (fun () -> Hashtbl.find_opt cache.files path) in
          let imports = match previous with
            | Some {stamp = Some stamp; imports; links; _} when Research_observation.unchanged stamp status -> Some (imports, links)
            | _ ->
                match read_theory ~poll path with
                | exception error when removed error -> None
                | text ->
                    poll ();
                    let digest = Workspace.digest text in
                    let (imports, links), imports_only = match previous with
                      | Some entry when entry.digest = digest -> (entry.imports, entry.links), entry.imports_only
                      | _ -> imports_of ~poll path text, None in
                    let after = try Some (Unix.lstat path) with Unix.Unix_error _ -> None in
                    if not (Option.fold ~none:false ~some:(Research_observation.same_status status) after) then
                      raise (Changed path);
                    Mutex.protect cache.lock (fun () ->
                        Hashtbl.replace cache.files path
                          {digest; stamp = Some (Research_observation.stamp ~observed status); imports; links; imports_only});
                    Some (imports, links) in
          Option.map (fun (imports, links) ->
              List.iter (fun linked -> Hashtbl.add linkers linked theory) links;
              let imports = if has_prelude && not (Namespace.in_prelude (Theory_name.of_string theory)) then prelude :: imports
                else imports in
              List.iter (fun imported -> Hashtbl.add importers imported theory) imports;
              theory, path) imports) files in
  let kept = Hashtbl.create (List.length present) in
  List.iter (fun (_, path) -> Hashtbl.replace kept path ()) present;
  Mutex.protect cache.lock (fun () ->
      Hashtbl.filter_map_inplace (fun path entry -> if Hashtbl.mem kept path then Some entry else None) cache.files);
  {paths = present; importers; linkers}

let protect_read action =
  let fail ?retryable message = Tool_failure.fail ?retryable Commit_import_index ("cannot index theory imports: " ^ message) in
  try action () with
  | Changed path -> fail ~retryable:true (path ^ " changed while it was read; retry")
  | Sys_error message -> fail message
  | Unix.Unix_error (error, operation, path) ->
      fail ~retryable:(missing error) (Printf.sprintf "%s %s: %s" operation path (Unix.error_message error))

let index ?(poll = fun () -> ()) cache ~root = protect_read (fun () ->
  let rec acquire () =
    poll ();
    if not (Mutex.try_lock cache.scan) then (Unix.sleepf 0.01; acquire ()) in
  acquire ();
  Fun.protect ~finally:(fun () -> Mutex.unlock cache.scan) @@ fun () ->
  (* A writer racing the scan usually finishes before a second pass. *)
  try scan cache ~poll root with Changed _ -> scan cache ~poll root)

let named names = List.map Theory_name.to_string names

let importers index names =
  let named = named names in
  List.concat_map (Hashtbl.find_all index.importers) named
  |> List.filter (fun theory -> not (List.mem theory named))
  |> List.sort_uniq String.compare |> List.map Theory_name.of_string

let linkers index names =
  let named = named names in
  List.concat_map (Hashtbl.find_all index.linkers) named
  |> List.filter (fun theory -> not (List.mem theory named))
  |> List.sort_uniq String.compare |> List.map Theory_name.of_string

let closure_names index names =
  let named = named names in
  let seen = Hashtbl.create 64 in
  let rec visit theory =
    List.iter (fun importer ->
        if not (Hashtbl.mem seen importer) && not (List.mem importer named) then (
          Hashtbl.replace seen importer (); visit importer)) (Hashtbl.find_all index.importers theory) in
  List.iter visit named;
  Hashtbl.fold (fun theory () found -> theory :: found) seen [] |> List.sort String.compare

let closure index names = List.map Theory_name.of_string (closure_names index names)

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
