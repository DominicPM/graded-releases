[@@@warning "+4"]

(** Source proposals; see the interface. *)
open Graded
module J = Graded_wire.Json
module Codec = Graded_wire.Codec
module Schemas = Research_schemas
module Environment = Research_environment
open Research_edit_checks

type publication = Standalone | Batch_member

type state =
  | Prepared of { base : Source.t }
  | Refused of { base : Source.t; reason : string }
  | Applied of { base : Source.t; key : string }

type removal = Source_present | Source_removed | Source_removal_synced
type destination = Destination_pending | Destination_unsynced of Research_commit.staged | Destination_installed

type importer_guard = { roots : Theory_name.t list; importers : string list }

type joined = { unjoined : Theory_name.t list; unchecked_references : string list }

type verdict = {
  dependencies : Research_observation.t list;
  importer_guard : importer_guard option;
  complete : bool;
  diagnostic : Diagnostic.t option;
  warnings : Diagnostic.t list;
  hints : Diagnostic.t list;
  preexisting : Diagnostic.t list;
  slow : J.t list;
  joined : joined option;
}

type kind = Theory_file | Manifest | Relocation

type edit = {
  kind : kind;
  libraries : Library.t option;
  existed : bool;
  after : string;
  text_file : (string * string) option;
  move_from : (Theory_name.t * Source.t) option;
  deletes : bool;
  publication : publication;
  mutable verdict : verdict;
  mutable destination : destination;
  mutable removal : removal;
  mutable state : state;
  applications : int Atomic.t;
}

let base edit = match edit.state with Prepared {base} | Refused {base; _} | Applied {base; _} -> base
let applied_key edit = match edit.state with Applied {key; _} -> Some key | Prepared _ | Refused _ -> None
let applied edit = Option.is_some (applied_key edit)
let installed edit = match edit.destination with
  | Destination_pending -> false
  | Destination_unsynced _ | Destination_installed -> true

let obj fields = J.Object fields
let str text = J.String text
let strings texts = J.Array (List.map str texts)
let refuse code message = Tool_failure.fail code message

let commit_failure refusal =
  let code : Tool_failure.Code.t = match refusal with
    | Research_commit.Empty_old _ -> Argument_invalid
    | Missing_old _ | Ambiguous_old _ -> Commit_replacement
    | Replacement_too_large -> Commit_source_limit
    | New_embedded_ml | Unverified_embedded_ml -> Commit_embedded_ml
    | Destination_changed -> Commit_destination_changed
    | Source_changed -> Commit_source_changed
    | Key_conflict -> Commit_key_conflict
    | Record_too_large -> Commit_record_too_large in
  Tool_failure.make code (Research_commit.describe refusal)

let committing action =
  try action () with Research_commit.Refused refusal ->
    let backtrace = Printexc.get_raw_backtrace () in
    Printexc.raise_with_backtrace (Tool_failure.Failed (commit_failure refusal)) backtrace

type content = Text of string | Text_file of string | Replacements of (string * string) list | Delete of string | Relocate
type move_from = { uri : string; base_digest : string }
type file = {
  uri : string;
  version : int option;
  base_digest : string option;
  move_from : move_from option;
  content : content;
}

let uri_field = Schemas.text "uri" ~description:"Destination file URI"
let version_field = Schemas.integer "version" ~description:"The destination's version, as the editor numbers it"
let base_digest_field = Schemas.text "baseDigest"
    ~description:"The content digest a prepared edit reported of the destination; refuses one whose content has changed since"
let move_from = {
  Codec.decode = (fun value ->
      {uri = Codec.member "uri" Codec.string value;
       base_digest = Codec.member "baseDigest" Codec.string value});
  encode = (fun (move : move_from) -> obj ["uri", str move.uri; "baseDigest", str move.base_digest]);
}
let move_from_field = Schemas.field "moveFrom"
    ~description:"Existing source to remove after installing this destination, with its required content digest; \
                  replacements then apply to this source's text. Given alone, without text, textFile or replacements, \
                  it moves the theory unchanged, keeping its name, to the root of the library that owns it once the \
                  batch's manifests apply"
    (obj ["type", str "object";
          "properties", obj ["uri", obj ["type", str "string"; "description", str "Source file URI"];
                             "baseDigest", obj ["type", str "string";
                                                  "description", str "Required source content digest"]];
          "required", strings ["uri"; "baseDigest"]])
    move_from
let deletion = {
  Codec.decode = (fun value -> Codec.member "baseDigest" Codec.string value);
  encode = (fun digest -> obj ["baseDigest", str digest]);
}
let delete_field = Schemas.field "delete"
    ~description:"Delete the file instead, given its required content digest; every theory importing it must be \
                  edited, moved or deleted in the same batch"
    (obj ["type", str "object";
          "properties", obj ["baseDigest", obj ["type", str "string";
                                                  "description", str "Required content digest of the file deleted"]];
          "required", strings ["baseDigest"]])
    deletion
let text_field = Schemas.text "text" ~description:"Complete proposed file text"
let text_file_field = Schemas.text "textFile"
    ~description:"Absolute path of a file holding the complete proposed text, in place of text: a regular file the \
                  server's user owns, beneath the system's temporary directory and outside the theory root; \
                  applying refuses it if its content has changed since preparing"
let replacement = {
  Codec.decode = (fun value -> Codec.member "old" Codec.string value, Codec.member "new" Codec.string value);
  encode = (fun (old, replacement) -> obj ["old", str old; "new", str replacement]);
}
let replacements_field = Schemas.field "replacements"
    ~description:"Replacements applied in order to the file's current content, or with moveFrom to the move source's; \
                  each old must occur exactly once at that point"
    (obj ["type", str "array";
          "items", obj ["type", str "object";
                        "properties", obj ["old", obj ["type", str "string"; "description", str "Exact text to replace"];
                                           "new", obj ["type", str "string"; "description", str "Replacement text"]];
                        "required", strings ["old"; "new"]]])
    (Codec.list replacement)

let file_properties = [Schemas.property uri_field; Schemas.property version_field; Schemas.property base_digest_field;
                       Schemas.property move_from_field; Schemas.property text_field; Schemas.property text_file_field;
                       Schemas.property replacements_field; Schemas.property delete_field]

let decode_file value =
  {uri = Schemas.required uri_field value; version = Schemas.optional version_field value;
   base_digest = Schemas.optional base_digest_field value;
   move_from = Schemas.optional move_from_field value;
   content = (match Schemas.optional text_field value, Schemas.optional text_file_field value,
                    Schemas.optional replacements_field value, Schemas.optional delete_field value with
       | Some text, None, None, None -> Text text
       | None, Some path, None, None -> Text_file path
       | None, None, Some replacements, None -> Replacements replacements
       | None, None, None, Some digest -> Delete digest
       | None, None, None, None when Option.is_some (Schemas.optional move_from_field value) -> Relocate
       | _ -> Tool_failure.invalid_argument
                "a file edit takes exactly one of text, textFile, replacements or delete, or moveFrom alone to move a \
                 theory unchanged to another library")}

(* A proposed text named by path, as a large generated theory is, so that it
   need not travel inline in the call. It is read only beneath the system's
   temporary directories, never beneath the theory root, and only from a
   regular file the server's user owns: the service reads no other file on
   a caller's behalf. *)
let text_file_roots () =
  List.sort_uniq String.compare (List.filter_map (fun directory ->
      try Some (Unix.realpath directory) with Unix.Unix_error _ -> None) ["/tmp"; Filename.get_temp_dir_name ()])

let read_text_file (environment : Environment.t) path =
  let refused reason = refuse Commit_text_file (Printf.sprintf "textFile %s %s" path reason) in
  if Filename.is_relative path then refused "is not an absolute path";
  let real = try Unix.realpath path with Unix.Unix_error (error, _, _) -> refused ("cannot be read: " ^ Unix.error_message error) in
  let beneath directory = String.starts_with ~prefix:(if directory = "/" then "/" else directory ^ "/") real in
  let root = Unix.realpath environment.root in
  if real = root || beneath root then refused "is beneath the theory root";
  if not (List.exists beneath (text_file_roots ())) then
    refused ("is not beneath a temporary directory (" ^ String.concat ", " (text_file_roots ()) ^ ")");
  let stat = Unix.stat real in
  if stat.st_kind <> Unix.S_REG then refused "is not a regular file";
  if stat.st_uid <> Unix.getuid () then refused "is not owned by the server's user";
  match Workspace.read_path real with
  | Ok source -> Source.text source
  | Error message -> refused ("cannot be read: " ^ message)

(* A textFile still holding the text of this digest, which was checked. *)
let text_file_unchanged environment (path, digest) =
  match read_text_file environment path with
  | text when Workspace.digest text = digest -> ()
  | _ -> refuse Commit_text_file_changed ("textFile changed since preparation: " ^ path)
  | exception Tool_failure.Failed failure ->
      refuse Commit_text_file_changed ("textFile changed since preparation: " ^ failure.error)

(* What a prepared edit checked is determined by theory names and source
   text. An editor opening or closing a dependency, or a file read through a
   differently spelled URI, changes the URI or version but not what was
   checked, so a prepared token survives it. *)
let same_text (a : Source.t) (b : Source.t) = Source.text a = Source.text b

(* A destination that is no longer the text an edit was prepared from, or
   was asked to be prepared from. *)
let destination_changed message = refuse Commit_destination_changed message

(* Applying always replaces the file on disk, and an open editor reloads it as
   an external change. A buffer whose text differs from the file holds unsaved
   work that the new file would overwrite, so the edit is refused instead. *)
let unsaved_buffer_uri (environment : Environment.t) name =
  List.find_opt (fun (d : Document_engine.document) -> Theory_name.to_string d.name = Theory_name.to_string name
      && (match Workspace.read environment.workspace name with
          | Ok saved -> Source.text saved <> Source.text d.source
          | Error _ -> true)) (Atomic.get environment.documents)
  |> Option.map (fun (d : Document_engine.document) -> Source.uri d.source)

let unsaved_buffer environment name = Option.is_some (unsaved_buffer_uri environment name)

let unsaved (environment : Environment.t) uris =
  List.filter (fun uri -> match Workspace.name_of_uri environment.workspace uri with
      | name -> unsaved_buffer environment name
      | exception Invalid_argument _ -> false) uris

let refuse_unsaved uris =
  refuse Commit_unsaved ("the destination has unsaved changes in the editor: " ^
    String.concat ", " uris ^ "; save or revert them, then prepare a fresh edit")

(* With libraries, a session edits only the theories of the libraries it
   writes; those of the others are read-only. A destination is judged by the
   libraries the batch proposes, when its manifests change them. *)
let writable ?workspace (environment : Environment.t) name =
  let workspace = Option.value workspace ~default:environment.workspace in
  Result.iter_error (refuse Commit_read_only) (Workspace.writable workspace name);
  Option.iter (fun uri -> refuse_unsaved [uri]) (unsaved_buffer_uri environment name)

(* The theory a file URI names in a workspace, as {!Environment.theory_of_uri}
   names it in the environment's. *)
let theory_in workspace uri = match Workspace.name_of_uri workspace uri with
  | name -> name
  | exception Invalid_argument reason -> Tool_failure.invalid_argument reason

(* Whether a URI names a library's manifest rather than a theory. *)
let manifest_uri uri = match Workspace.path_of_uri uri with
  | path -> Filename.basename path = Library.manifest_file
  | exception Invalid_argument _ -> false

(* A service sees only the buffers of the editor it is attached to, if any,
   so it asks the editors it cannot see which of the destinations hold
   unsaved changes: the one serving the root, unless it is attached to that
   one, as when it is of another build or appeared after this service
   started, and those of other windows of the same folder. Preparing writes
   nothing, so it is refused only for changes an editor reports; without
   every answer, applying cannot know that it would lose none, so it
   refuses. *)
let editor_writable ~applying (environment : Environment.t) uris =
  if uris <> [] then
    match Research_buffers.unsaved ~editor:(not (Atomic.get environment.editor)) ~root:environment.root uris with
    | Research_buffers.No_editor | Unsaved [] -> ()
    | Unsaved uris -> refuse_unsaved uris
    | Unknown _ when not applying -> ()
    | Unknown reason ->
        Tool_failure.fail ~retryable:true Commit_editor
          ("a language server for this root could not say whether the destination has unsaved changes (" ^ reason
           ^ "); apply again shortly, and if it persists, restart that language server")

(* A file to delete: its theory and its digest-checked text. *)
(* Removing a theory's file removes the file its name resolves to. A symbolic
   link is another path to that file, so removing it would leave the theory
   in place while the edit's check assumed it gone; the link is not deleted
   or moved through its theory, and the target file is named instead. *)
let refuse_link uri =
  match[@warning "-4"] Unix.lstat (Workspace.path_of_uri uri) with
  | {Unix.st_kind = Unix.S_LNK; _} ->
      Tool_failure.invalid_argument (Printf.sprintf
        "%s is a symbolic link; delete or move the file it links to, which holds the theory" uri)
  | _ | exception Unix.Unix_error _ -> ()

let propose_deletion (environment : Environment.t) read_disk (file : file) expected =
  if Option.is_some file.version || Option.is_some file.base_digest || Option.is_some file.move_from then
    Tool_failure.invalid_argument "a deletion takes only uri and delete {baseDigest}";
  let name = Environment.theory_of_uri environment file.uri in
  writable environment name;
  refuse_link file.uri;
  let source = match read_disk name with
    | Ok source -> source
    | Error message -> refuse Source_unavailable message in
  let digest = Workspace.digest (Source.text source) in
  if digest <> expected then
    destination_changed (Printf.sprintf "%s has changed since its delete base %s: its content digest is now %s"
                           file.uri expected digest);
  name, source

(* A proposed file: its destination's text, whether it existed, the new
   text, and the new text as a source. *)
let propose ?(destinations : Workspace.t option) (environment : Environment.t) read_disk file =
  let destinations = Option.value destinations ~default:environment.workspace in
  let name = theory_in destinations file.uri in
  writable ~workspace:destinations environment name;
  let relocation = Option.map (fun (move : move_from) ->
      let source_name = Environment.theory_of_uri environment move.uri in
      if Theory_name.components source_name = Theory_name.components name then
        Tool_failure.invalid_argument
          "moveFrom source and destination must differ, unless the move gives no new text: a theory moved to another \
           library keeps its name and text, and is edited in another batch";
      writable environment source_name;
      refuse_link move.uri;
      let source = match read_disk source_name with
        | Ok source -> source
        | Error message -> refuse Source_unavailable message in
      let digest = Workspace.digest (Source.text source) in
      if digest <> move.base_digest then
        destination_changed (Printf.sprintf "%s has changed since its moveFrom base %s: its content digest is now %s"
                               move.uri move.base_digest digest);
      source_name, source) file.move_from in
  let before, existed = match read_disk name with
    | Ok source -> source, true
    | Error message ->
        if Sys.file_exists (Workspace.path_of_uri file.uri) then refuse Source_unavailable message;
        Source.make ~uri:file.uri ~version:0 "", false in
  (match file.version with
   | Some version when version <> Environment.editor_version environment before ->
       destination_changed (Printf.sprintf "%s is at version %d, not %d" file.uri (Environment.editor_version environment before) version)
   | _ -> ());
  (* The text an edit is made against, named by its content digest. *)
  (match file.base_digest with
   | Some expected when not existed ->
       destination_changed (Printf.sprintf "%s does not exist, so it is not the base %s" file.uri expected)
   | Some expected when expected <> Workspace.digest (Source.text before) ->
       destination_changed (Printf.sprintf "%s has changed since its base %s: its content digest is now %s"
                              file.uri expected (Workspace.digest (Source.text before)))
   | _ -> ());
  (match relocation, existed, file.base_digest with
   | Some _, true, None ->
       destination_changed (Printf.sprintf "%s already exists; replacing a move destination requires its baseDigest"
                              file.uri)
   | _ -> ());
  (* A move's replacements rewrite its digest-checked source, since the
     destination's own text, if any, is replaced. The moved theory's header
     must come to name its destination, so a move changes some text. *)
  let after = match file.content, relocation with
    | Text text, _ -> text
    | Text_file path, _ -> read_text_file environment path
    | Replacements [], Some _ ->
        Tool_failure.invalid_argument "a move with replacements needs at least one, since the moved theory's header must name its \
                     destination"
    | Replacements replacements, Some (_, source) ->
        committing (fun () -> Research_commit.apply_replacements (Source.text source) replacements)
    | Replacements replacements, None ->
        if not existed then Tool_failure.invalid_argument "replacements need an existing file; create a new file with text";
        committing (fun () -> Research_commit.apply_replacements (Source.text before) replacements)
    | (Delete _ | Relocate), _ -> Tool_failure.invalid_argument "a deletion or relocation is proposed as one" in
  if String.length after > Document_engine.default_limits.max_document_bytes then
    refuse Commit_source_limit "the proposed theory exceeds the 8 MiB source limit";
  let proposed = try Source.make ~uri:(Source.uri before) ~version:(Source.version before + 1) after
    with Refusal.Refused {reason; _} -> refuse Commit_source_encoding ("the proposed theory is not valid text: " ^ reason) in
  name, (before, existed, after, proposed, relocation)

(* A theory moved, with its name and text, from the root of the library that
   owns it now to the root of the library that owns it once the batch's
   manifests apply: its name, its destination's URI and its digest-checked
   source. Nothing of its check changes, so it is not checked again. *)
let propose_relocation ~destinations (environment : Environment.t) read_disk (file : file) =
  let move = match file.move_from with
    | Some move -> move
    | None -> Tool_failure.invalid_argument "a relocation names its source with moveFrom" in
  if Option.is_some file.version || Option.is_some file.base_digest then
    Tool_failure.invalid_argument "a relocation takes only uri and moveFrom: its destination does not exist yet";
  let name = theory_in destinations file.uri in
  let source_name = Environment.theory_of_uri environment move.uri in
  if Theory_name.components source_name <> Theory_name.components name then
    Tool_failure.invalid_argument (Printf.sprintf
      "a move without new text keeps its theory's name, but %s names %s and %s names %s; give the moved theory's text \
       or replacements naming its destination" move.uri (Theory_name.to_string source_name) file.uri
      (Theory_name.to_string name));
  let path = Workspace.path_of_uri file.uri in
  (* The file a theory's name gives beneath its owner's root, now and once
     the manifests apply: the same file when its owner stays. *)
  if Workspace.path destinations name = Workspace.path environment.workspace name then
    Tool_failure.invalid_argument (Printf.sprintf
      "%s moves %s onto its own file: a theory moves unchanged only to the root of another library, which owns it \
       once the batch's manifests apply" file.uri (Theory_name.to_string name));
  writable ~workspace:destinations environment name;
  writable environment source_name;
  refuse_link move.uri;
  if Sys.file_exists path then
    destination_changed (Printf.sprintf "%s already exists; a theory moves to another library only where no file is" file.uri);
  let source = match read_disk source_name with
    | Ok source -> source
    | Error message -> refuse Source_unavailable message in
  let digest = Workspace.digest (Source.text source) in
  if digest <> move.base_digest then
    destination_changed (Printf.sprintf "%s has changed since its moveFrom base %s: its content digest is now %s"
                           move.uri move.base_digest digest);
  name, file.uri, source

(* A library's manifest: its URI, its root, its text before the edit if it
   existed, and its new text. The libraries it makes are checked together
   with the other manifests of the batch. *)
let propose_manifest (environment : Environment.t) (file : file) =
  if Option.is_none environment.libraries then
    Tool_failure.invalid_argument (Printf.sprintf
      "%s is a library's manifest, which only a session over libraries changes: this session's root holds no %s"
      file.uri Library.manifest_file);
  if Option.is_some file.move_from then Tool_failure.invalid_argument "a library's manifest is not moved";
  let path = Workspace.path_of_uri file.uri in
  let before = match Workspace.read_path path with
    | Ok source -> Some source
    | Error message -> if Sys.file_exists path then refuse Source_unavailable message else None in
  (match file.base_digest, before with
   | Some expected, None -> destination_changed (Printf.sprintf "%s does not exist, so it is not the base %s" file.uri expected)
   | Some expected, Some source when expected <> Workspace.digest (Source.text source) ->
       destination_changed (Printf.sprintf "%s has changed since its base %s: its content digest is now %s"
                              file.uri expected (Workspace.digest (Source.text source)))
   | _ -> ());
  let after = match file.content, before with
    | Text text, _ -> text
    | Text_file path, _ -> read_text_file environment path
    | Replacements replacements, Some source ->
        committing (fun () -> Research_commit.apply_replacements (Source.text source) replacements)
    | Replacements _, None -> Tool_failure.invalid_argument "replacements need an existing file; create a new file with text"
    | Delete _, _ -> Tool_failure.invalid_argument "a library's manifest is not deleted by an edit"
    | Relocate, _ -> Tool_failure.invalid_argument "a library's manifest is not moved" in
  file.uri, Filename.dirname path, before, after

let poll () = Option.iter Search_control.poll (Environment.active_control ())

(* Publish the proposals an applied edit made canonical, and record their
   images. This only spares later loads, and a restarted engine, from
   checking again what the edit wrote: the application is
   recorded before it, and a promotion that fails or is cancelled leaves the
   edit applied. A failure is a defect of promotion, so the server reports
   it on standard error. *)
let promote (environment : Environment.t) =
  try ignore (Theory_loader.promote_proposals ?control:(Environment.active_control ()) environment.authority
                ~read:(Workspace.read environment.workspace)) with
  | Search_control.Cancelled -> ()
  | exn when not (Control_exception.is_control exn) ->
      Stderr_line.print ("graded_mcp: promoting the proposals of an applied edit failed, and later loads will \
                          check its theories again: " ^ Printexc.to_string exn)

(* A removed theory must not strand any direct importer. *)
let ensure_no_stranded_importers index ~removed ~touched =
  if removed <> [] then
    match Research_dependants.importers index removed
          |> List.filter (fun name -> not (List.mem (Theory_name.to_string name) touched)) with
    | [] -> ()
    | stranded ->
        refuse Commit_importers
          (Printf.sprintf "%s still imported by %s; edit or delete each importer in the same batch"
             (String.concat ", " (List.map Theory_name.to_string removed)
              ^ if List.length removed = 1 then " is" else " are")
             (String.concat ", " (List.map Theory_name.to_string stranded)))

(* A removed theory's [theory@] links in other theories would no longer
   resolve, which the documentation build refuses, so each linking theory
   must change with it. *)
let ensure_no_stranded_links index ~removed ~touched =
  if removed <> [] then
    match Research_dependants.linkers index removed
          |> List.filter (fun name -> not (List.mem (Theory_name.to_string name) touched)) with
    | [] -> ()
    | stranded ->
        refuse Commit_links
          (Printf.sprintf "%s still linked to by the documentation of %s; edit each link in the same batch"
             (String.concat ", " (List.map Theory_name.to_string removed)
              ^ if List.length removed = 1 then " is" else " are")
             (String.concat ", " (List.map Theory_name.to_string stranded)))

(* The observations a check's verdict rests on. The loader reads the
   theories it checks or joins and, through their imports, those they import,
   with the prelude that every theory outside it imports implicitly and the
   reserved base, whose availability decides how each is loaded; an edited
   theory is followed through both its proposed text and its text on disk,
   against which its earlier failures are compared. A diagnostic may also
   read a theory that merely declares a constant of a name written there, to
   suggest importing it. Such a read decides no verdict, so the edit does not
   go stale when that unrelated theory changes. The closure follows each
   text's import tokens, which name at least every theory the loader parses
   as imported; if a text cannot be tokenised, every observation is kept. *)
let verdict_observations (environment : Environment.t) ~root ~captured ~proposed names =
  let reached = Hashtbl.create 256 in
  let exception Untokenised in
  let imports name digest text =
    match Research_dependants.imports environment.dependants ~path:(Filename.concat root (Workspace.file name)) ~digest text with
    | Some imports -> imports
    | None -> raise Untokenised in
  let rec visit name =
    let key = Theory_name.to_string name in
    if not (Hashtbl.mem reached key) then (
      Hashtbl.replace reached key ();
      let texts = (match List.assoc_opt key proposed with
          | Some source -> let text = Source.text source in [Workspace.digest text, text]
          | None -> [])
        @ (match Hashtbl.find_opt captured key with
            | Some (Ok source, observation) ->
                Option.fold ~none:[] ~some:(fun digest -> [digest, Source.text source]) (Research_observation.digest observation)
            | Some (Error _, _) | None -> []) in
      List.iter (fun (digest, text) ->
          List.iter (fun imported -> match Theory_name.of_string imported with
              | imported -> visit imported
              | exception Graded.Refusal.Refused _ -> ()) (imports name digest text)) texts) in
  let observed = Hashtbl.fold (fun key (_, observation) observed -> (key, observation) :: observed) captured [] in
  match List.iter visit (Namespace.prelude :: Theory.name environment.base :: names) with
  | () -> List.filter (fun (key, _) -> Hashtbl.mem reached key) observed
  | exception Untokenised -> observed

(* Every proposed file of a request is checked in one load, together with the
   theories beneath the root that import one, directly or not. Unchanged
   theories are reused from the warm authority, each proposal is checked once
   over the others, and the unchanged closure checked on the way becomes warm.
   Everything a commit does not write is read from disk, since that is what
   the commit changes; a destination with unsaved editor changes is refused.

   An importer that only imports can fail only where its imports are joined
   (Theory.import), so it is joined over the imports at hand, never checked
   by loading everything it imports; the closure still passes through it. *)
let prepare ?(publication = Standalone) ?(every_error = false) (environment : Environment.t) ~dependants files =
  (* A destination or move source is writable only while no editor holds
     unsaved work in it, so its text is the file's. *)
  let read_disk, _ = Environment.disk_read environment in
  (* Availability selects implicit imports and the built-in base. An absent
     source appearing later changes the checked environment just as an edit
     to a source that was present does. Each theory is read once, observing
     its digest and stamp, and diagnostics may read from checking domains. *)
  let captured = Hashtbl.create 64 and captured_lock = Mutex.create () in
  let read name =
    let key = Theory_name.to_string name in
    match Mutex.protect captured_lock (fun () -> Hashtbl.find_opt captured key) with
    | Some (source, _) -> source
    | None ->
        let read = Research_observation.read environment.workspace name in
        Mutex.protect captured_lock (fun () ->
            match Hashtbl.find_opt captured key with
            | Some (source, _) -> source
            | None -> Hashtbl.replace captured key read; fst read) in
  let bytes = ref 0 in
  let account size =
    if size > environment.commit_source_limit - !bytes then
      refuse Commit_source_limit
        (Printf.sprintf "the batch's original and proposed sources exceed %d MiB; prepare smaller batches"
           (environment.commit_source_limit / (1024 * 1024)));
    bytes := !bytes + size in
  (* The batch's manifests propose the libraries in which its destinations
     are named and its moves are judged, before any theory is read. *)
  let manifests = List.filter_map (fun file ->
      if manifest_uri file.uri then (poll (); Some (propose_manifest environment file)) else None) files in
  List.iter (fun (_, _, before, after) ->
      Option.iter (fun source -> account (String.length (Source.text source))) before;
      account (String.length after)) manifests;
  let proposed_libraries = match manifests, environment.libraries with
    | [], _ | _, None -> None
    | _, Some libraries ->
        match Library.propose libraries (List.map (fun (_, root, _, after) -> root, after) manifests) with
        | Ok proposed -> Some proposed
        | Error message -> refuse Commit_structure ("the batch's manifests do not make a consistent set of libraries: " ^ message) in
  let destinations = Option.map Library.workspace proposed_libraries in
  (* A theory moved unchanged to another library carries a digest, not text:
     it does not count against the batch's source allowance. *)
  let entries = List.map (fun file ->
      poll ();
      if manifest_uri file.uri then `Manifest (List.find (fun (uri, _, _, _) -> uri = file.uri) manifests)
      else match file.content with
      | Delete digest ->
          let name, source = propose_deletion environment read_disk file digest in
          account (String.length (Source.text source));
          `Deletion (name, source)
      | Relocate ->
          `Relocation (propose_relocation ~destinations:(Option.value destinations ~default:environment.workspace)
                         environment read_disk file)
      | Text _ | Text_file _ | Replacements _ ->
          let ((_, (before, _, after, _, move)) as proposal) = propose ?destinations environment read_disk file in
          account (String.length (Source.text before));
          account (String.length after);
          Option.iter (fun (_, source) -> account (String.length (Source.text source))) move;
          `Proposal proposal) files in
  let manifest_uris = List.map (fun (uri, _, _, _) -> uri) manifests in
  if List.length manifest_uris <> List.length (List.sort_uniq String.compare manifest_uris) then
    Tool_failure.invalid_argument "a batch cannot edit one library's manifest twice";
  let proposals = List.filter_map (function
      | `Proposal proposal -> Some proposal | `Deletion _ | `Relocation _ | `Manifest _ -> None) entries
  and deletions = List.filter_map (function
      | `Deletion deletion -> Some deletion | `Proposal _ | `Relocation _ | `Manifest _ -> None) entries
  and relocations = List.filter_map (function
      | `Relocation relocation -> Some relocation | `Proposal _ | `Deletion _ | `Manifest _ -> None) entries in
  (* Embedded OCaml is compared before anything is checked. A changed tail that
     does not parse hides its commands; the syntax failure explaining it is
     reported once the proposal has been checked, which never lets it through. *)
  let unverified = List.filter_map (fun (name, (before, _, _, proposed, relocation)) ->
      match committing (fun () -> Research_commit.no_new_ml (Option.fold ~none:before ~some:snd relocation) proposed) with
      | Research_commit.Verified -> None
      | Research_commit.Unverified -> Some name) proposals in
  let touched = List.concat_map (fun (name, (before, _, _, _, relocation)) ->
      (Theory_name.to_string name, Source.uri before) ::
      Option.fold ~none:[] ~some:(fun (source_name, source) ->
        [Theory_name.to_string source_name, Source.uri source]) relocation) proposals
    @ List.map (fun (name, source) -> Theory_name.to_string name, Source.uri source) deletions
    @ List.map (fun (name, _, source) -> Theory_name.to_string name, Source.uri source) relocations in
  editor_writable ~applying:false environment (List.map snd touched @ List.map (fun (_, uri, _) -> uri) relocations);
  let touched_names = List.map fst touched in
  if List.length touched_names <> List.length (List.sort_uniq String.compare touched_names) then
    Tool_failure.invalid_argument "a batch cannot edit or move the same theory twice, or chain moves";
  let touched_set = Hashtbl.create (List.length touched_names) in
  List.iter (fun name -> Hashtbl.replace touched_set name ()) touched_names;
  let removed = List.filter_map (fun (_, (_, _, _, _, relocation)) ->
      Option.map (fun (name, _) -> Theory_name.to_string name) relocation) proposals
    @ List.map (fun (name, _) -> Theory_name.to_string name) deletions in
  (* Checking reads every theory it loads through this, so the proposals
     are indexed once. *)
  let proposed_texts = Hashtbl.create (List.length proposals) in
  List.iter (fun (name, (_, _, _, proposed, _)) -> Hashtbl.replace proposed_texts (Theory_name.to_string name) proposed)
    (List.rev proposals);
  let removed_names = Hashtbl.create (List.length removed) in
  List.iter (fun name -> Hashtbl.replace removed_names name ()) removed;
  let read_proposed candidate =
    let name = Theory_name.to_string candidate in
    match Hashtbl.find_opt proposed_texts name with
    | Some proposed -> Ok proposed
    | None when Hashtbl.mem removed_names name -> Error "the theory is removed by this prepared edit"
    | None -> read candidate in
  let roots = List.map fst proposals in
  let removed_roots = List.filter_map (fun (_, (_, _, _, _, relocation)) -> Option.map fst relocation) proposals
    @ List.map fst deletions in
  let touched_name name = Hashtbl.mem touched_set (Theory_name.to_string name) in
  let root = Unix.realpath environment.root in
  let parsed = List.map (fun (name, (_, _, _, proposed, _)) -> name, Theory_syntax.parse proposed) proposals in
  (* A relocated theory's header is unchanged, but its library, and so what
     it may import and which directory owner exports it, is not. *)
  let relocated_headers = List.map (fun (name, _, source) -> name, Theory_syntax.parse source) relocations in
  let libraries = Option.map (fun current -> current, Option.value proposed_libraries ~default:current) environment.libraries in
  (* The index of every theory the session reads, by library root, which
     finds the importers of what the batch changes, removes or moves. *)
  let index_roots () = Environment.index_roots environment in
  let library_index = ref None in
  let index_now () = match !library_index with
    | Some index -> index
    | None ->
        let index = Research_dependants.index ~poll environment.dependants ~roots:(index_roots ()) in
        library_index := Some index; index in
  Option.iter (fun (current, proposed) ->
      if relocations <> [] || Option.is_some proposed_libraries then
        check_libraries ~current ~proposed ~index:(index_now ())
          ~changed:(List.filter_map (fun (_, root, _, after) ->
              Result.to_option (Library.parse_manifest ~path:(Filename.concat root Library.manifest_file) after)
              |> Option.map (fun (manifest : Library.manifest) -> manifest.name)) manifests)
          ~relocated:(List.map (fun (name, _, _) -> name) relocations) ~removed:removed_roots
          ~headers:(parsed @ relocated_headers)) libraries;
  check_structure ?libraries ~workspace:environment.workspace ~touched:touched_names ~removed (parsed @ relocated_headers);
  check_style ~workspace:environment.workspace proposals;
  (* An edited theory that only imports, such as a directory's owner, is
     joined over the imports at hand like an importer that only imports,
     rather than checked by loading every theory it imports: what is in the
     batch is checked as usual, and the rest is joined warm or left out. *)
  let umbrellas = List.filter_map (fun (name, header) -> match header with
      | Ok (document : Theory_syntax.t) when Theory_syntax.imports_only document
                                         && Theory_name.components document.name = Theory_name.components name
                                         && Theory_name.components name <> Theory_name.components (Theory.name environment.base) ->
          Some name
      | Ok _ | Error _ -> None) parsed in
  let umbrella name = List.exists (fun other -> Theory_name.components other = Theory_name.components name) umbrellas in
  let checked_roots = List.filter (fun name -> not (umbrella name)) roots in
  (* A removed theory's importers would no longer load, so each must change
     with it, whether or not the importers are checked. One scan serves both. *)
  let index = if dependants || removed_roots <> [] then Some (index_now ()) else None in
  Option.iter (fun index ->
      ensure_no_stranded_importers index ~removed:removed_roots ~touched:touched_names;
      ensure_no_stranded_links index ~removed:removed_roots ~touched:touched_names) index;
  let found = match index with
    | Some index when dependants -> Research_dependants.find ~poll environment.dependants index (roots @ removed_roots)
    | Some _ | None -> [] in
  let importer_guard = if dependants then Some {
      roots = roots @ removed_roots;
      importers = List.map (fun (d : Research_dependants.dependant) -> Theory_name.to_string d.theory) found
    } else None in
  let unique names = List.sort_uniq (fun left right -> String.compare (Theory_name.to_string left) (Theory_name.to_string right)) names in
  let importers = List.filter_map (fun (d : Research_dependants.dependant) ->
      if d.imports_only || touched_name d.theory then None else Some d.theory) found |> unique
  and joins = List.filter_map (fun (d : Research_dependants.dependant) ->
      if d.imports_only && not (touched_name d.theory) then Some d.theory else None) found |> unique in
  let check ~proposals ~joins read names =
    Theory_loader.shared_check_joining ~jobs:environment.jobs ~concurrent_reads:true ?control:(Environment.active_control ())
      ?on_steps:(Environment.count_theory_steps ()) ~on_activity:(Domain.DLS.get Environment.activity_sink)
      ~requester:Environment.requester ?backend:environment.backend
      ~proposals ~joins environment.authority ~read names |> Environment.unwrap in
  let outcomes, joined =
    if roots = [] && importers = [] && joins = [] then [], []
    else check ~proposals:roots ~joins:(umbrellas @ joins) read_proposed (checked_roots @ importers) in
  let same name (other, _) = Theory_name.components other = Theory_name.components name in
  (* A joined edit's outcome is its join's: its private entry, or the
     conflict or failed import that stopped it. *)
  let rec outcome name =
    match List.find_opt (same name) outcomes, List.find_opt (same name) joined with
    | Some (_, outcome), _ -> outcome
    | None, Some (_, (Theory_loader.Joined _, Some entry)) -> Ok entry
    | None, Some (_, (Join_failed diagnostic, _)) -> Error (diagnostic, None)
    | None, Some (_, (Join_blocked failed, _)) ->
        let diagnostic = match List.find_map (fun (_, outcome) -> own_failure failed outcome) outcomes with
          | Some (diagnostic, _) -> diagnostic
          | None when List.exists (same failed) joined || List.exists (same failed) outcomes ->
              fst (Result.get_error (outcome failed))
          | None ->
              let _, (_, _, _, proposed, _) = List.find (same name) proposals in
              Diagnostic.error ~code:Diagnostic.Import_source ~phase:Diagnostic.Declaration (Source.whole proposed)
                (Theory_name.to_string failed ^ ", which this theory imports, fails to check") in
        Error (diagnostic, None)
    | None, Some (_, (Joined _, None)) | None, None -> invalid_arg ("prepare: no outcome for " ^ Theory_name.to_string name) in
  let joined_edit name = match List.find_opt (same name) joined with
    | Some (_, (Theory_loader.Joined {unloaded}, Some entry)) when umbrella name -> Some (unloaded, entry)
    | Some (_, ((Theory_loader.Joined _ | Join_failed _ | Join_blocked _), _)) | None -> None in
  let documentation name proposed =
    let warnings = documentation_warnings name proposed (outcome name) in
    match Option.map (fun (prefix, entry) -> prefix, Theory_loader.checked entry) (joined_edit name) with
    | Some (_ :: _, Some checked) -> partial_documentation checked warnings
    | Some _ | None -> warnings, [] in
  (* The importers joined, reported with the other importers. *)
  let joined = List.filter (fun (name, _) -> not (touched_name name)) joined in
  if every_error then (
    (* A failure located in the file but at no command, such as a conflict
       between its imports, is its only one. *)
    let surveyed = survey environment (List.filter_map (fun (name, _) ->
        Option.map (fun (diagnostic, prefix) -> name, prefix, diagnostic) (own_failure name (outcome name))) proposals) in
    let failures = List.map (fun (name, (_, _, _, proposed, _)) ->
        match outcome name, List.find_opt (same name) surveyed with
        | Ok _, _ -> name, Either.Left []
        | _, Some (_, failures) -> name, Either.Left failures
        | Error ((diagnostic : Diagnostic.t), _), None when Source.uri diagnostic.primary.source = Source.uri proposed ->
            name, Either.Left [{Theory_document.command = diagnostic.primary; diagnostic; dependencies = []}]
        | Error (diagnostic, _), None -> name, Either.Right diagnostic) proposals in
    (* Only non-empty findings are surveyed. *)
    let surveyed = List.filter_map (function[@warning "-4"] name, Either.Left (_ :: _ as found) -> Some (name, found) | _ -> None) failures
    and blocked = List.filter_map (function[@warning "-4"] name, Either.Right diagnostic -> Some (name, diagnostic) | _ -> None) failures in
    if surveyed <> [] || blocked <> [] then raise (errors surveyed blocked));
  List.iter (fun name -> match outcome name with
      | Error (diagnostic, _) -> raise (Diagnostic.Rejected diagnostic)
      | Ok _ -> raise (Tool_failure.Failed (commit_failure Unverified_embedded_ml))) unverified;
  (match List.concat_map (fun (name, (_, _, _, proposed, _)) -> fst (documentation name proposed)) proposals with
   | [] -> ()
   | warnings -> raise (documentation_failure warnings));
  (* A failure after the edited text, or in an importer, is compared with the
     theory's outcome before the edit. *)
  let later name (before, existed, after, _, _) =
    match own_failure name (outcome name) with
    | Some (_, prefix) when existed && Research_commit.changed_end (Source.text before) after <= prefix.failed_command.start -> true
    | _ -> false in
  (* An importer the edit leaves checking may still have its documentation
     broken, as by a removed declaration a link names, which the
     documentation build would refuse; one with documentation warnings is
     compared with its check before the edit too. *)
  let documented = List.filter (fun name ->
      Result.is_ok (outcome name) && own_documentation_warnings name (outcome name) <> []) importers in
  let compared = List.filter_map (fun (name, proposal) -> if later name proposal then Some name else None) proposals
                 @ List.filter (fun name -> Option.is_some (own_failure name (outcome name))) importers
                 @ documented in
  let conflicts = List.filter_map (function
      | name, (Theory_loader.Join_failed _, _) -> Some name
      | _, ((Theory_loader.Joined _ | Join_blocked _), _) -> None) joined in
  let previous, previous_joins =
    if compared = [] && conflicts = [] then [], [] else check ~proposals:[] ~joins:conflicts read compared in
  let dependencies =
    verdict_observations environment ~root ~captured
      ~proposed:(List.map (fun (name, (_, _, _, proposed, _)) -> Theory_name.to_string name, proposed) proposals)
      (roots @ importers @ joins)
    |> List.filter (fun (key, _) -> not (Hashtbl.mem touched_set key))
    |> List.sort (fun (left, _) (right, _) -> String.compare left right) |> List.map snd in
  (* Every break is collected before the edit is refused. *)
  let broken = ref [] in
  let broke name diagnostic reason = broken := (name, diagnostic, reason) :: !broken in
  let edits = List.map2 (fun (file : file) -> function
      | `Proposal (name, (before, existed, after, proposed, move_from)) ->
          let complete, diagnostic = match outcome name with
            | Ok _ -> true, None
            | Error (diagnostic, Some prefix) when later name (before, existed, after, proposed, move_from) ->
                if already_failing previous name diagnostic prefix then false, Some diagnostic
                else (broke name diagnostic "the edit makes a later command fail in"; false, Some diagnostic)
            | Error (diagnostic, _) -> raise (Diagnostic.Rejected diagnostic) in
          let text_file = match file.content with
            | Text_file path -> Some (path, Workspace.digest after)
            | Text _ | Replacements _ | Delete _ | Relocate -> None in
          (* Every other warning, such as one about a statement's grade,
             leaves the edit appliable and is reported with it, as the
             library's validation will report it. *)
          let original = match move_from with
            | Some (_, source) -> Source.text source
            | None -> if existed then Source.text before else "" in
          let stage stage compute = receipt_stage ~stage proposed compute in
          let slow, slow_hints = stage "slow-checking advice" (fun () -> slow_advice name proposed (outcome name)) in
          let hints = slow_hints @ stage "hints" (fun () -> hints proposed (outcome name))
                      @ stage "style advice" (fun () -> style_advice ~original proposed) in
          let preexisting = stage "hint scope" (fun () -> preexisting_hints ~original proposed hints) in
          let warnings = List.filter (fun warning -> not (Documentation.analysed warning)) (file_warnings proposed (outcome name)) in
          let joined = Option.map (fun (unjoined, _) ->
              {unjoined; unchecked_references = snd (documentation name proposed)}) (joined_edit name) in
          {kind = Theory_file; existed; after; text_file; move_from; deletes = false; publication; libraries = proposed_libraries;
           verdict = {dependencies; importer_guard; complete; diagnostic; warnings; hints; preexisting; slow; joined};
           destination = Destination_pending; removal = Source_present;
           state = Prepared {base = before}; applications = Atomic.make 0}
      | `Deletion (_, source) ->
          {kind = Theory_file; existed = true; after = ""; text_file = None; move_from = None; deletes = true; publication;
           libraries = proposed_libraries;
           verdict = {dependencies; importer_guard; complete = false; diagnostic = None; warnings = []; hints = []; preexisting = [];
                      slow = []; joined = None};
           destination = Destination_pending; removal = Source_present;
           state = Prepared {base = source}; applications = Atomic.make 0}
      | `Relocation (name, uri, source) ->
          (* Its new text is its source's own, shared rather than copied. A
             relocated theory is not checked: its name and text, and so its
             check and its image, are those it has now. *)
          {kind = Relocation; existed = false; after = Source.text source; text_file = None; move_from = Some (name, source);
           deletes = false; publication; libraries = proposed_libraries;
           verdict = {dependencies; importer_guard; complete = true; diagnostic = None; warnings = []; hints = []; preexisting = [];
                      slow = []; joined = None};
           destination = Destination_pending; removal = Source_present;
           state = Prepared {base = Source.make ~uri ~version:0 ""}; applications = Atomic.make 0}
      | `Manifest (uri, _, before, after) ->
          {kind = Manifest; existed = Option.is_some before; after;
           text_file = (match file.content with
               | Text_file path -> Some (path, Workspace.digest after)
               | Text _ | Replacements _ | Delete _ | Relocate -> None);
           move_from = None; deletes = false; publication; libraries = proposed_libraries;
           verdict = {dependencies; importer_guard; complete = true; diagnostic = None; warnings = []; hints = []; preexisting = [];
                      slow = []; joined = None};
           destination = Destination_pending; removal = Source_present;
           state = Prepared {base = Option.value before ~default:(Source.make ~uri ~version:0 "")};
           applications = Atomic.make 0}) files entries in
  let documentation_broken name =
    match List.find_opt (same name) previous with
    | Some (_, earlier) ->
        new_documentation_warnings ~before:(own_documentation_warnings name earlier)
          (own_documentation_warnings name (outcome name))
    | None -> [] in
  let report = List.map (fun name ->
      let status = match outcome name, own_failure name (outcome name) with
        | Ok _, _ when List.exists (same name) previous -> (
            match documentation_broken name with
            | [] -> "checked"
            | warning :: _ -> broke name warning "the edit breaks the documentation of the importing theory"; "broken")
        | Ok _, _ -> "checked"
        | _, Some (diagnostic, prefix) ->
            if already_failing previous name diagnostic prefix then "failing before the edit"
            else (broke name diagnostic "the edit breaks the importing theory"; "broken")
        | Error _, None -> "blocked" in
      obj ["theory", str (Theory_name.to_string name); "status", str status]) importers in
  (* A theory that only imports is joined rather than checked; only a
     conflict the edit causes refuses it. *)
  let joined_report = List.map (fun (name, (join, _)) ->
      let fields = match join with
        | Theory_loader.Joined {unloaded} ->
            ["status", str "imports only"; "unjoinedImports", strings (List.map Theory_name.to_string unloaded)]
        | Join_blocked _ -> ["status", str "blocked"]
        | Join_failed diagnostic ->
            match Option.bind (List.find_opt (same name) previous_joins)
                (function _, (Theory_loader.Join_failed earlier, _) -> Some earlier
                        | _, ((Theory_loader.Joined _ | Join_blocked _), _) -> None) with
            | Some earlier when earlier.message = diagnostic.message ->
                ["status", str "failing before the edit"]
            | _ -> broke name diagnostic "the edit breaks the importing theory"; ["status", str "broken"] in
      obj (("theory", str (Theory_name.to_string name)) :: fields)) joined in
  if !broken <> [] then (
    let blocked = List.filter (fun name -> Result.is_error (outcome name) && Option.is_none (own_failure name (outcome name)))
        importers
      @ List.filter_map (function
          | name, (Theory_loader.Join_blocked _, _) -> Some name
          | _, ((Theory_loader.Joined _ | Join_failed _), _) -> None) joined in
    let order (left, _, _) (right, _, _) = String.compare (Theory_name.to_string left) (Theory_name.to_string right) in
    raise (breaks (List.stable_sort order (List.rev !broken)) (unique blocked)));
  let report = List.map snd (List.sort (fun (a, _) (b, _) -> String.compare a b)
      (List.map2 (fun name entry -> Theory_name.to_string name, entry) importers report
       @ List.map2 (fun (name, _) entry -> Theory_name.to_string name, entry) joined joined_report)) in
  edits, report

(* A prepared token goes stale once anything it checked changes on disk, and
   that includes every importer it rechecked or joined, up to the root
   umbrella, so most other applications make it stale. Its edits are the same
   proposal made against the same bases: each is prepared again exactly as a
   fresh request naming those bases by digest would be, against what is now
   on disk and reusing the warm checks. The text checked is the text the
   token held, so a textFile must still hold it, and a destination that did
   not exist must still not exist. *)
let refresh ?every_error (environment : Environment.t) ~dependants edits =
  let publication = match edits with
    | edit :: _ -> edit.publication
    | [] -> invalid_arg "refresh: no edits" in
  let digest source = Workspace.digest (Source.text source) in
  (* The state is read under the brief state mutex; the files are read
     outside it, so that a refresh never waits for an application's I/O. *)
  let files = List.map (fun edit ->
      let before, state, started = Mutex.protect environment.state_lock (fun () ->
          base edit, edit.state, installed edit || edit.removal <> Source_present) in
      (match state with
       | Applied _ -> refuse Commit_applied "this token was applied; prepare a fresh edit against the file as it is now"
       | Prepared _ | Refused _ when started ->
           refuse Commit_applied
             "this token was applied in part; apply it again to resume it, or prepare a fresh edit against the files as they are now"
       | Prepared _ | Refused _ -> ());
      if edit.deletes then
        {uri = Source.uri before; version = None; base_digest = None; move_from = None; content = Delete (digest before)}
      else (
        if not edit.existed && Sys.file_exists (Workspace.path_of_uri (Source.uri before)) then
          destination_changed (Printf.sprintf "%s did not exist when the edit was prepared, but now does"
                                 (Source.uri before));
        Option.iter (text_file_unchanged environment) edit.text_file;
        let move_from = Option.map (fun (_, source) -> {uri = Source.uri source; base_digest = digest source}) edit.move_from in
        {uri = Source.uri before; version = None;
         base_digest = (if edit.existed then Some (digest before) else None);
         move_from;
         content = (match edit.kind with Relocation -> Relocate | Theory_file | Manifest -> Text edit.after)})) edits in
  let refreshed, report = prepare ~publication ?every_error environment ~dependants files in
  (* A destination that existed is named by its base digest, so preparing
     refuses it once it is absent. One that did not exist is named by no
     digest, so preparing would take a file created since the check above
     as the base; that is refused here. *)
  let refreshed = List.map2 (fun (old : edit) (edit : edit) ->
      if not old.existed && edit.existed then
        destination_changed (Printf.sprintf "%s did not exist when the edit was prepared, but now does"
                               (Source.uri (base edit)));
      {edit with text_file = old.text_file}) edits refreshed in
  refreshed, report

let diagnostic_json edit = Option.fold ~none:J.Null ~some:Research_diagnostic.render edit.verdict.diagnostic

(* A single receipt or hint page lists at most this many diagnostics. A
   batch reserves a share of its detail budget for every member. *)
let listed_hints = 20
let batch_hint_limit count = min listed_hints (160 / max 1 count)

let hint_counts hints =
  let counts = List.fold_left (fun counts (hint : Diagnostic.t) ->
      let code = Diagnostic.code_name hint.code in
      match List.assoc_opt code counts with
      | Some count -> (code, count + 1) :: List.remove_assoc code counts
      | None -> (code, 1) :: counts) [] hints in
  obj (List.map (fun (code, count) -> code, J.integer count) (List.sort compare counts))

let hints_fields ~offset ~limit hints =
  let page = List.filteri (fun index _ -> index >= offset && index - offset < limit) hints in
  ["hints", J.Array (List.map Research_diagnostic.render page);
   "hintCounts", hint_counts hints;
   "hintsTruncated", J.Bool (offset + List.length page < List.length hints)]

module Hint_scope = struct
  type t = Changed | All
end

(* A receipt's hints: in the changed scope, those on lines the edit carried
   over unchanged are left out of the list and counted by code instead, so
   that a small edit to a file with much earlier advice reports what it
   did. Every hint is still counted, and still paged by the hints action. *)
let receipt_hints ~scope ~limit verdict =
  let listed = match scope with
    | Hint_scope.All -> verdict.hints
    | Changed -> List.filter (fun hint -> not (List.memq hint verdict.preexisting)) verdict.hints in
  let page = List.filteri (fun index _ -> index < limit) listed in
  ["hints", J.Array (List.map Research_diagnostic.render page);
   "hintCounts", hint_counts verdict.hints;
   "preexistingHintCounts", hint_counts verdict.preexisting;
   "hintsTruncated", J.Bool (List.length page < List.length verdict.hints)]

(* A page of an edit's hints. Given a code, the page is of that code's hints,
   and every one of them, not only the page's, has its first suggested fix
   merged into one set of edits, so that all the fixes of one kind can be
   applied from one reply. *)
let hint_page (environment : Environment.t) token ~offset ~limit ?code edit =
  let uri, all = Mutex.protect environment.state_lock (fun () ->
      Source.uri (base edit), edit.verdict.hints) in
  let hints = match code with
    | None -> all
    | Some code -> List.filter (fun (hint : Diagnostic.t) -> Diagnostic.code_name hint.code = code) all in
  let total = List.length hints in
  let next = if offset < total && total - offset > limit then J.integer (offset + limit) else J.Null in
  let fixes = match code with
    | None -> []
    | Some _ ->
        let files, skipped = Research_diagnostic.combined_fixes hints in
        ["fixEdits", J.Array files; "fixesSkipped", J.integer skipped] in
  obj (["token", str token; "uri", str uri; "nextHintOffset", next]
       @ hints_fields ~offset ~limit hints @ fixes)

let move_json (edit : edit) = match edit.move_from with
  | None -> J.Null
  | Some (_, source) -> obj ["uri", str (Source.uri source);
                             "baseDigest", str (Workspace.digest (Source.text source))]

let text_file_json (edit : edit) = match edit.text_file with
  | None -> J.Null
  | Some (path, digest) -> obj ["path", str path; "digest", str digest]

(* An edit that only imports was joined, not checked by loading every
   theory it imports. *)
let joined_json (edit : edit) = match edit.verdict.joined with
  | None -> J.Null
  | Some {unjoined; unchecked_references} ->
      obj ["status", str "imports only"; "unjoinedImports", strings (List.map Theory_name.to_string unjoined);
           "uncheckedReferences", strings unchecked_references]

let kind_word = function Theory_file -> "theory" | Manifest -> "manifest" | Relocation -> "relocation"

let prepared_receipt ?(hint_scope = Hint_scope.Changed) ?(hint_limit = listed_hints) token edit =
  let before = base edit in
  obj (["token", str token; "kind", str (kind_word edit.kind); "uri", str (Source.uri before);
        "version", J.integer (Source.version before);
       "baseDigest", (if edit.existed then str (Workspace.digest (Source.text before)) else J.Null);
       "moveFrom", move_json edit; "textFile", text_file_json edit; "delete", J.Bool edit.deletes;
       "beforeBytes", J.integer (String.length (Source.text before)); "afterBytes", J.integer (String.length edit.after);
       "importable", J.Bool edit.verdict.complete; "diagnostic", diagnostic_json edit; "joined", joined_json edit;
       "warnings", J.Array (List.map Research_diagnostic.render (Research_diagnostic.misreadings_first edit.verdict.warnings));
       "slow", J.Array edit.verdict.slow;
       "status", str "prepared"]
       @ receipt_hints ~scope:hint_scope ~limit:hint_limit edit.verdict)

module Status = struct
  type t = Partial | Prepared | Applied | Refused

  let word = function
    | Partial -> "partial"
    | Prepared -> "prepared"
    | Applied -> "applied"
    | Refused -> "refused"
end

let edit_status edit =
  match edit.state with
  | Prepared _ when (installed edit && Option.is_some edit.move_from)
                    || (edit.deletes && edit.removal <> Source_present) -> Status.Partial
  | Prepared _ -> Status.Prepared
  | Applied _ -> Status.Applied
  | Refused _ -> Status.Refused

let status ?(hint_scope = Hint_scope.Changed) ?(hint_limit = listed_hints) token edit =
  obj (["token", str token; "kind", str (kind_word edit.kind);
       "status", str (Status.word (edit_status edit));
       "message", (match edit.state with Refused {reason; _} -> str reason | Prepared _ | Applied _ -> J.Null);
       "uri", str (Source.uri (base edit)); "importable", J.Bool edit.verdict.complete;
       "moveFrom", move_json edit; "delete", J.Bool edit.deletes; "sourceRemoved", J.Bool (edit.removal <> Source_present);
       "diagnostic", diagnostic_json edit; "saved", J.Bool (applied edit); "slow", J.Array edit.verdict.slow]
       @ receipt_hints ~scope:hint_scope ~limit:hint_limit edit.verdict)

let status_with_source ?hint_scope ?hint_limit (environment : Environment.t) token ~include_source edit =
  Mutex.protect environment.state_lock (fun () ->
      let receipt = status ?hint_scope ?hint_limit token edit in
      if include_source then obj (J.as_object receipt @ ["before", str (Source.text (base edit)); "after", str edit.after])
      else receipt)

let batch_status edits =
  let statuses = List.map edit_status edits in
  if List.for_all ((=) Status.Applied) statuses then "applied"
  else if List.for_all ((=) Status.Prepared) statuses then "prepared"
  else if List.mem Status.Refused statuses then "partial_or_refused"
  else "in_progress"

let batch_receipt token members =
  obj ["token", str token; "status", str (batch_status (List.map fst members));
       "edits", J.Array (List.map snd members); "atomic", J.Bool false;
       "slow", J.Array (Research_slow.of_receipts (List.map snd members))]
