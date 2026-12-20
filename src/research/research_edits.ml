[@@@warning "+4"]

(** Source proposals; see the interface. *)
open Graded
module J = Graded_wire.Json
module Codec = Graded_wire.Codec
module Schemas = Research_schemas
module Environment = Research_environment

type publication = Standalone | Batch_member

type state =
  | Prepared of { base : Source.t }
  | Refused of { base : Source.t; reason : string }
  | Applied of { base : Source.t; key : string }

type removal = Source_present | Source_removed | Source_removal_synced

type importer_guard = { roots : Theory_name.t list; importers : string list }

type joined = { unjoined : Theory_name.t list; unchecked_references : string list }

type verdict = {
  dependencies : Research_observation.t list;
  importer_guard : importer_guard option;
  complete : bool;
  diagnostic : Diagnostic.t option;
  warnings : Diagnostic.t list;
  hints : Diagnostic.t list;
  joined : joined option;
}

type edit = {
  existed : bool;
  after : string;
  text_file : (string * string) option;
  move_from : (Theory_name.t * Source.t) option;
  deletes : bool;
  publication : publication;
  mutable verdict : verdict;
  mutable destination_installed : bool;
  mutable destination_sync : Research_commit.staged option;
  mutable removal : removal;
  mutable state : state;
  applications : int Atomic.t;
}

let base edit = match edit.state with Prepared {base} | Refused {base; _} | Applied {base; _} -> base
let applied_key edit = match edit.state with Applied {key; _} -> Some key | Prepared _ | Refused _ -> None
let applied edit = Option.is_some (applied_key edit)

let obj fields = J.Object fields
let str text = J.String text
let strings texts = J.Array (List.map str texts)
let refuse code message = Tool_failure.fail code message

type content = Text of string | Text_file of string | Replacements of (string * string) list | Delete of string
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
                  replacements then apply to this source's text"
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
       | _ -> Tool_failure.invalid_argument "a file edit takes exactly one of text, textFile, replacements or delete")}

(* A proposed text named by path, as a large generated theory is, so that it
   need not travel inline in the call. It is read only beneath the system's
   temporary directories, never beneath the theory root, and only from a
   regular file the server's user owns: the service reads no other file on
   a caller's behalf. *)
let text_file_roots () =
  List.sort_uniq String.compare (List.filter_map (fun directory ->
      try Some (Unix.realpath directory) with Unix.Unix_error _ -> None) ["/tmp"; Filename.get_temp_dir_name ()])

let read_text_file (environment : Environment.t) path =
  let refused reason = refuse "commit.text_file" (Printf.sprintf "textFile %s %s" path reason) in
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
  | _ -> refuse "commit.text_file_changed" ("textFile changed since preparation: " ^ path)
  | exception Tool_failure.Failed failure ->
      refuse "commit.text_file_changed" ("textFile changed since preparation: " ^ failure.error)

(* What a prepared edit checked is determined by theory names and source
   text. An editor opening or closing a dependency, or a file read through a
   differently spelled URI, changes the URI or version but not what was
   checked, so a prepared token survives it. *)
let same_text (a : Source.t) (b : Source.t) = Source.text a = Source.text b

(* A destination that is no longer the text an edit was prepared from, or
   was asked to be prepared from. *)
let destination_changed message = refuse "commit.destination_changed" message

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
  refuse "commit.unsaved" ("the destination has unsaved changes in the editor: " ^
    String.concat ", " uris ^ "; save or revert them, then prepare a fresh edit")

let writable environment name =
  Option.iter (fun uri -> refuse_unsaved [uri]) (unsaved_buffer_uri environment name)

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
    match Research_socket.unsaved ~editor:(not (Atomic.get environment.editor)) ~root:environment.root uris with
    | Research_socket.No_editor | Unsaved [] -> ()
    | Unsaved uris -> refuse_unsaved uris
    | Unknown _ when not applying -> ()
    | Unknown reason ->
        Tool_failure.fail ~retryable:true "commit.editor"
          ("a language server for this root could not say whether the destination has unsaved changes (" ^ reason
           ^ "); apply again shortly, and if it persists, restart that language server")

(* A theory's own failure, at a command of its own. *)
(* Only a failure in the theory's own prefix counts. *)
let[@warning "-4"] own_failure name = function
  | Error (diagnostic, Some (prefix : Theory_document.prefix))
    when Theory_name.components prefix.document.name = Theory_name.components name -> Some (diagnostic, prefix)
  | _ -> None

(* Whether a failure is the one the theory already had before the edit: the
   same message at a command of the same text. *)
let already_failing previous name (diagnostic : Diagnostic.t) (prefix : Theory_document.prefix) =
  match Option.bind (List.find_opt (fun (other, _) -> Theory_name.components other = Theory_name.components name) previous)
          (fun (_, outcome) -> own_failure name outcome) with
  | Some ((earlier : Diagnostic.t), earlier_prefix) ->
      earlier.message = diagnostic.message
      && Source.slice earlier_prefix.failed_command = Source.slice prefix.failed_command
  | None -> false

(* Every theory an edit breaks, each with its diagnostic and why it counts,
   and the importers left unchecked beneath them; the failure is located at
   the first break. One wave of a large change thus shows its whole
   frontier, not one theory at a time. *)
let breaks broken blocked =
  let line (name, diagnostic, reason) =
    Printf.sprintf "%s %s: %s" reason (Theory_name.to_string name) (Research_diagnostic.text diagnostic) in
  let first = match broken with (_, diagnostic, _) :: _ -> diagnostic | [] -> invalid_arg "breaks: nothing broken" in
  let listed = match broken with
    | [single] -> line single
    | _ -> Printf.sprintf "the edit breaks %d theories:\n%s" (List.length broken)
             (String.concat "\n" (List.map (fun broken -> "- " ^ line broken) broken)) in
  let unchecked = match blocked with
    | [] -> ""
    | _ -> Printf.sprintf "\n%d importing %s blocked beneath a broken one, so not checked: %s" (List.length blocked)
             (if List.length blocked = 1 then "theory is" else "theories are")
             (String.concat ", " (List.map Theory_name.to_string blocked)) in
  Tool_failure.Failed (Tool_failure.make "commit.breaks" ~diagnostic:(Research_diagnostic.render first) (listed ^ unchecked))

(* Every failure of the edited files, asked for in place of the first: each
   theory that failed of itself is checked past each failed command
   (Theory_document.survey), and one blocked beneath a failed import is
   named with the import's failure. *)
let errors surveyed blocked =
  let entry name status needs diagnostic =
    obj ["theory", str (Theory_name.to_string name); "status", str status; "needs", strings needs;
         "diagnostic", Research_diagnostic.render diagnostic] in
  let entries = List.concat_map (fun (name, failures) ->
      List.map (fun (failure : Theory_document.failure) ->
          entry name (if failure.dependencies = [] then "failed" else "unavailable")
            (List.map fst failure.dependencies) failure.diagnostic) failures) surveyed
    @ List.map (fun (name, diagnostic) -> entry name "blocked" [] diagnostic) blocked in
  let lines = List.concat_map (fun (name, failures) ->
      List.map (fun (failure : Theory_document.failure) ->
          Printf.sprintf "- %s: %s" (Theory_name.to_string name) (Research_diagnostic.text failure.diagnostic)) failures) surveyed
    @ List.map (fun (name, diagnostic) ->
        Printf.sprintf "- %s, blocked beneath a failed import: %s" (Theory_name.to_string name) (Research_diagnostic.text diagnostic))
      blocked in
  let failed = List.fold_left (fun count (_, failures) -> count + List.length (List.filter (fun (failure : Theory_document.failure) ->
      failure.dependencies = []) failures)) 0 surveyed in
  let unavailable = List.fold_left (fun count (_, failures) -> count + List.length failures) 0 surveyed - failed in
  let first = match surveyed, blocked with
    | (_, (failure : Theory_document.failure) :: _) :: _, _ -> failure.diagnostic
    | _, (_, diagnostic) :: _ -> diagnostic
    | _ -> invalid_arg "errors: nothing failed" in
  let counted count one many = Printf.sprintf "%d %s" count (if count = 1 then one else many) in
  let parts = List.filter_map Fun.id [
      (if failed = 0 then None else Some (counted failed "failing command" "failing commands"));
      (if unavailable = 0 then None
       else Some (counted unavailable "command not checked since it needs what failed"
                    "commands not checked since they need what failed"));
      (if blocked = [] then None
       else Some (counted (List.length blocked) "file blocked beneath a failed import" "files blocked beneath a failed import"))] in
  Tool_failure.Failed (Tool_failure.make "commit.errors" ~diagnostic:(Research_diagnostic.render first) ~errors:entries
    (Printf.sprintf "the edited files have %s:\n%s" (String.concat ", " parts) (String.concat "\n" lines)))

(* Every edited theory that failed of itself, checked past each failure
   (Theory_document.survey) once the load has ended: what a check stopped
   at its first failure never reached. A survey may take as long as the
   check, so each theory is surveyed under an allowance of its own, as a
   load checks it, the theories at once on as many processors as the load
   may use, and each reports how far it has come ({!Theory_loader.Surveying}),
   so that a long survey is seen as one. The caller surveys too, and waits
   for its helpers before it returns, as {!Theory_scheduler.assist} asks. *)
let survey (environment : Environment.t) failed =
  let report = Domain.DLS.get Environment.activity_sink and on_steps = Environment.count_theory_steps () in
  let control = Search_control.resolve (Environment.active_control ()) in
  let failed = Array.of_list failed in
  let surveyed = Array.make (Array.length failed) None in
  let next = Atomic.make 0 and finished = Atomic.make 0 in
  let one control index =
    let name, (prefix : Theory_document.prefix), diagnostic = failed.(index) in
    let used = ref 0 in
    let outcome = match
        let allowance = Theory_resources.source_steps ~control prefix.document in
        let budget = Search_control.start {Search_control.default with max_steps = allowance} in
        Search_control.quiet budget;
        let local = Search_control.worker budget ~cancelled:(fun () -> Search_control.poll control; false) ~trace:None in
        Fun.protect ~finally:(fun () -> used := Search_control.used local) (fun () ->
            Theory_document.survey ~control:local prefix diagnostic
              ~on_progress:(fun count command -> report (Theory_loader.Surveying (name, count, command))))
      with
      | failures -> Ok failures
      | exception error -> Error (error, Printexc.get_raw_backtrace ()) in
    report (Theory_loader.Finished name);
    surveyed.(index) <- Some (outcome, !used);
    Atomic.incr finished in
  let rec work control =
    let index = Atomic.fetch_and_add next 1 in
    if index < Array.length failed then (one control index; work control) in
  Theory_scheduler.assist ~jobs:(max 1 (min environment.jobs (Array.length failed))) ~control (fun control ->
      work control;
      while Atomic.get finished < Array.length failed do Search_control.poll control; Unix.sleepf 0.01 done);
  let outcomes = Array.map (function Some outcome -> outcome | None -> invalid_arg "survey: a theory was not surveyed") surveyed in
  Option.iter (fun count -> count (Array.fold_left (fun total (_, used) -> total + used) 0 outcomes)) on_steps;
  Array.to_list (Array.map2 (fun (name, _, _) (outcome, _) -> match outcome with
      | Ok failures -> name, failures
      | Error (error, backtrace) -> Printexc.raise_with_backtrace error backtrace) failed outcomes)

(* The documentation warnings of the edited files, each with its theory:
   a reference naming no kind of declaration, no declaration or several,
   and prose the documentation would not show as written. They are found
   by the check itself, with the theory's links to theories it does not
   import, so the edit that writes them is refused here rather than by a
   later documentation build. *)
let documentation_failure warnings =
  let first = match warnings with (_, warning) :: _ -> warning | [] -> invalid_arg "documentation_failure: no warning" in
  let entries = List.map (fun (name, warning) ->
      obj ["theory", str (Theory_name.to_string name); "status", str "documentation"; "needs", strings [];
           "diagnostic", Research_diagnostic.render warning]) warnings in
  let lines = List.map (fun (name, warning) ->
      Printf.sprintf "- %s: %s" (Theory_name.to_string name) (Research_diagnostic.text warning)) warnings in
  Tool_failure.Failed (Tool_failure.make "commit.documentation" ~diagnostic:(Research_diagnostic.render first) ~errors:entries
    (Printf.sprintf "the edited files' documentation has %d %s:\n%s" (List.length warnings)
       (if List.length warnings = 1 then "warning" else "warnings") (String.concat "\n" lines)))

(* The warnings the check of an edited file reported in its new text. *)
let file_warnings (proposed : Source.t) = function
  | Ok (entry : Theory_loader.entry) ->
      (match entry.checked with
       | Some checked ->
           checked.warnings @ List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
           |> List.filter (fun (warning : Diagnostic.t) ->
               warning.severity = Diagnostic.Warning && Source.uri warning.primary.source = Source.uri proposed)
       | None -> [])
  | Error _ -> []

let documentation_warnings name proposed outcome =
  List.filter_map (fun warning -> if Documentation.analysed warning then Some (name, warning) else None)
    (file_warnings proposed outcome)

(* The documentation warnings of a checked theory's own text. *)
let own_documentation_warnings name = function
  | Ok ({checked = Some checked; _} : Theory_loader.entry) as outcome ->
      List.map snd (documentation_warnings name checked.document.source outcome)
  | Ok _ | Error _ -> []

(* The documentation warnings an edit gives an importer that it did not have
   before: its text is unchanged, so a warning it had stands at the same
   place with the same message. *)
let new_documentation_warnings ~before after =
  List.filter (fun (warning : Diagnostic.t) ->
      not (List.exists (fun (earlier : Diagnostic.t) ->
          earlier.code = warning.code && String.equal earlier.message warning.message
          && Source.same_extent earlier.primary warning.primary) before)) after

(* A theory joined over only some of its imports resolves its documentation
   among those alone, so a reference to a declaration that it could not
   resolve may name one of an import left out. Such a reference is reported
   as unchecked instead of refusing the edit; a misspelt kind, an ambiguity
   and a link to a theory, which reads only that theory's header, are judged
   as a full check judges them. *)
let partial_documentation (checked : Theory_document.checked) warnings =
  let documentation =
    Option.to_list (Theory.documentation checked.theory (Documentation.theory_entity (Theory.name checked.theory)))
    @ List.concat_map (fun (result : Theory_document.result) -> List.map snd result.documented) checked.results in
  let unresolved = List.concat_map (fun documentation ->
      List.filter (fun (reference : Documentation.reference) ->
          Option.is_none reference.target && reference.kind <> Some Documentation.Theory
          && not (String.contains reference.written '@')) (Documentation.references documentation)) documentation in
  let unchecked (reference : Documentation.reference) (_, (warning : Diagnostic.t)) =
    warning.code = Diagnostic.Documentation_link && Source.same_extent reference.label warning.primary in
  List.filter (fun warning -> not (List.exists (fun reference -> unchecked reference warning) unresolved)) warnings,
  List.filter_map (fun (reference : Documentation.reference) ->
      if List.exists (unchecked reference) warnings then
        Some (Option.fold ~none:"" ~some:(fun kind -> Documentation.kind_name kind ^ "@") reference.kind ^ reference.written)
      else None) unresolved

(* The hints of an edited file, the warnings a client presents as hints
   ({!Diagnostic.presentation}): advice that never refuses it. *)
let hints (proposed : Source.t) = function
  | Ok (entry : Theory_loader.entry) ->
      (match entry.checked with
       | Some checked ->
           List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
           |> List.filter (fun (hint : Diagnostic.t) ->
               Diagnostic.presentation hint.code <> Diagnostic.Plain
               && Source.uri hint.primary.source = Source.uri proposed)
       | None -> [])
  | Error _ -> []

(* The style advice an edit introduces ({!Style.advice}), each at its line
   of the new text: advice the original text has on a line of the same
   text is not the edit's. Like hints, it never refuses the edit. *)
let style_advice ~original (proposed : Source.t) =
  let text = Source.text proposed in
  let keyed text = let lines = Array.of_list (String.split_on_char '\n' text) in
    List.map (fun (line, message) ->
        (line, message), (message, if line >= 1 && line <= Array.length lines then String.trim lines.(line - 1) else ""))
      (Style.advice text) in
  let remaining = Hashtbl.create 16 in
  List.iter (fun (_, key) -> Hashtbl.replace remaining key (1 + Option.value ~default:0 (Hashtbl.find_opt remaining key)))
    (keyed original);
  List.filter_map (fun ((line, message), key) ->
      match Hashtbl.find_opt remaining key with
      | Some count when count > 0 -> Hashtbl.replace remaining key (count - 1); None
      | Some _ | None ->
          let start = Source.offset proposed {Source.line = line - 1; character = 0} in
          let range = Source.range proposed start (start + String.length (Source.line proposed (line - 1))) in
          Some {(Diagnostic.warning ~code:Diagnostic.Style_advice ~phase:Diagnostic.Parsing range message)
                with severity = Diagnostic.Information}) (keyed text)

(* In a library, the edit keeps every directory's owner complete where it
   acts, which is found from headers alone, before any theory is checked. A
   proposal that does not parse is refused by its check instead. *)
let check_structure ~root ~touched ~removed parsed =
  if Library_wiring.is_library root then (
    let parsed = List.map (fun (name, header) -> Theory_name.to_string name, header) parsed in
    if List.for_all (fun (_, header) -> Result.is_ok header) parsed then (
      let changes = List.filter_map (fun (name, header) -> Result.to_option header |> Option.map (fun header -> name, Some header)) parsed
        @ List.map (fun name -> name, None) removed in
      match Library_wiring.audit_change ~before:(Library_wiring.disk root) ~after:(Library_wiring.disk ~changes root) touched with
      | [] -> ()
      | defects ->
          refuse "commit.structure" (Printf.sprintf
            "the edit breaks the library's structure: each directory's owner publicly imports exactly its other \
             theories and its subdirectories' owners, in order, and the theories it changes keep the library's \
             placement and naming conventions:\n%s"
            (String.concat "\n" (List.map (fun defect -> "- " ^ defect) defects)))))

(* The style findings of a text, each with the trimmed text of its line,
   except a failure to parse, which the text's check reports. *)
let style_findings text =
  let lines = Array.of_list (String.split_on_char '\n' text) in
  List.filter_map (fun (line, message) ->
      if String.starts_with ~prefix:"cannot parse" message then None
      else Some (line, message, if line >= 1 && line <= Array.length lines then String.trim lines.(line - 1) else ""))
    (Style.check_file text)

(* The findings of [after] that [before] does not have. A finding of the
   whole text ({!Style.whole_text_measures}) answers for itself by its
   message and measure, wherever its first occurrence moves: it is the
   edit's when [before] lacks it or the edit raises its measure. Otherwise
   each of [before] answers for one of [after] with the same message on a
   line of the same text, wherever the edit moved it, and a finding on a
   line the edit changed is the edit's own. *)
let introduced_style ~before ~after =
  match style_findings after with
  | [] -> []
  | found ->
      let measured = Style.whole_text_measures after and was = Style.whole_text_measures before in
      let remaining = Hashtbl.create 16 in
      List.iter (fun (_, message, text) ->
          if not (List.mem_assoc message was) then
            Hashtbl.replace remaining (message, text) (1 + Option.value ~default:0 (Hashtbl.find_opt remaining (message, text))))
        (style_findings before);
      List.filter (fun (_, message, text) ->
          match List.assoc_opt message measured with
          | Some measure -> (match List.assoc_opt message was with Some before -> measure > before | None -> true)
          | None ->
              match Hashtbl.find_opt remaining (message, text) with
              | Some count when count > 0 -> Hashtbl.replace remaining (message, text) (count - 1); false
              | Some _ | None -> true) found

(* In a library, an edited file gains no style finding: each one the new
   text has and its original lacks refuses the batch, with the replacements
   that correct those the source determines ({!Style.fix}) when applied
   after the edit. Findings the file already had never refuse it. *)
let check_style ~root proposals =
  if Library_wiring.is_library root then (
    let found = List.filter_map (fun (name, (before, existed, after, _, relocation)) ->
        let original = match relocation with
          | Some (_, source) -> Source.text source
          | None -> if existed then Source.text before else "" in
        match introduced_style ~before:original ~after with
        | [] -> None
        | findings ->
            let fixed = match Style.fix after with Ok fixed -> fixed | Error _ -> after in
            let left = introduced_style ~before:original ~after:fixed in
            let corrected (_, message, text) = not (List.exists (fun (_, message', text') -> message = message' && text = text') left) in
            Some (name, Source.uri before, findings, corrected, Research_commit.replacements after fixed)) proposals in
    if found <> [] then (
      let lines = List.concat_map (fun (name, _, findings, corrected, _) ->
          List.map (fun ((line, message, _) as finding) ->
              Printf.sprintf "- %s:%d: %s%s" (Theory_name.to_string name) line message
                (if corrected finding then " (corrected by the replacements)" else "")) findings) found in
      let entries = List.map (fun (name, uri, findings, corrected, replacements) ->
          obj ["theory", str (Theory_name.to_string name); "uri", str uri; "status", str "style";
               "findings", J.Array (List.map (fun ((line, message, _) as finding) ->
                   obj ["line", J.integer line; "message", str message; "corrected", J.Bool (corrected finding)]) findings);
               "replacements", J.Array (List.map (fun (old, next) -> obj ["old", str old; "new", str next]) replacements)])
          found in
      let count = List.fold_left (fun count (_, _, findings, _, _) -> count + List.length findings) 0 found in
      raise (Tool_failure.Failed (Tool_failure.make "commit.style" ~errors:entries (Printf.sprintf
          "the edit introduces %d style %s:\n%s\nEach file's replacements, applied after the edit's own, correct \
           those marked; the rest need judgement." count (if count = 1 then "finding" else "findings")
          (String.concat "\n" lines))))))

(* A file to delete: its theory and its digest-checked text. *)
let propose_deletion (environment : Environment.t) read_disk (file : file) expected =
  if Option.is_some file.version || Option.is_some file.base_digest || Option.is_some file.move_from then
    Tool_failure.invalid_argument "a deletion takes only uri and delete {baseDigest}";
  let name = Environment.theory_of_uri environment file.uri in
  writable environment name;
  let source = match read_disk name with
    | Ok source -> source
    | Error message -> refuse "source.unavailable" message in
  let digest = Workspace.digest (Source.text source) in
  if digest <> expected then
    destination_changed (Printf.sprintf "%s has changed since its delete base %s: its content digest is now %s"
                           file.uri expected digest);
  name, source

(* A proposed file: its destination's text, whether it existed, the new
   text, and the new text as a source. *)
let propose (environment : Environment.t) read_disk file =
  let name = Environment.theory_of_uri environment file.uri in
  writable environment name;
  let relocation = Option.map (fun (move : move_from) ->
      let source_name = Environment.theory_of_uri environment move.uri in
      if Theory_name.components source_name = Theory_name.components name then
        Tool_failure.invalid_argument "moveFrom source and destination must differ";
      writable environment source_name;
      let source = match read_disk source_name with
        | Ok source -> source
        | Error message -> refuse "source.unavailable" message in
      let digest = Workspace.digest (Source.text source) in
      if digest <> move.base_digest then
        destination_changed (Printf.sprintf "%s has changed since its moveFrom base %s: its content digest is now %s"
                               move.uri move.base_digest digest);
      source_name, source) file.move_from in
  let before, existed = match read_disk name with
    | Ok source -> source, true
    | Error message ->
        if Sys.file_exists (Workspace.path_of_uri file.uri) then refuse "source.unavailable" message;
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
    | Replacements replacements, Some (_, source) -> Research_commit.apply_replacements (Source.text source) replacements
    | Replacements replacements, None ->
        if not existed then Tool_failure.invalid_argument "replacements need an existing file; create a new file with text";
        Research_commit.apply_replacements (Source.text before) replacements
    | Delete _, _ -> Tool_failure.invalid_argument "a deletion is proposed as one" in
  if String.length after > Document_engine.default_limits.max_document_bytes then
    refuse "commit.source_limit" "the proposed theory exceeds the 8 MiB source limit";
  let proposed = Source.make ~uri:(Source.uri before) ~version:(Source.version before + 1) after in
  name, (before, existed, after, proposed, relocation)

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
        refuse "commit.importers"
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
        refuse "commit.links"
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
              | exception (Failure _ | Graded.Kernel.Refused _ | Graded.Refusal.Refused _) -> ()) (imports name digest text)) texts) in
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
      refuse "commit.source_limit"
        (Printf.sprintf "the batch's original and proposed sources exceed %d MiB; prepare smaller batches"
           (environment.commit_source_limit / (1024 * 1024)));
    bytes := !bytes + size in
  let entries = List.map (fun file ->
      poll ();
      match file.content with
      | Delete digest ->
          let name, source = propose_deletion environment read_disk file digest in
          account (String.length (Source.text source));
          Either.Right (name, source)
      | Text _ | Text_file _ | Replacements _ ->
          let ((_, (before, _, after, _, move)) as proposal) = propose environment read_disk file in
          account (String.length (Source.text before));
          account (String.length after);
          Option.iter (fun (_, source) -> account (String.length (Source.text source))) move;
          Either.Left proposal) files in
  let proposals = List.filter_map Either.find_left entries and deletions = List.filter_map Either.find_right entries in
  (* Embedded OCaml is compared before anything is checked. A changed tail that
     does not parse hides its commands; the syntax failure explaining it is
     reported once the proposal has been checked, which never lets it through. *)
  let unverified = List.filter_map (fun (name, (before, _, _, proposed, relocation)) ->
      match Research_commit.no_new_ml (Option.fold ~none:before ~some:snd relocation) proposed with
      | Research_commit.Verified -> None
      | Research_commit.Unverified -> Some name) proposals in
  let touched = List.concat_map (fun (name, (before, _, _, _, relocation)) ->
      (Theory_name.to_string name, Source.uri before) ::
      Option.fold ~none:[] ~some:(fun (source_name, source) ->
        [Theory_name.to_string source_name, Source.uri source]) relocation) proposals
    @ List.map (fun (name, source) -> Theory_name.to_string name, Source.uri source) deletions in
  editor_writable ~applying:false environment (List.map snd touched);
  let touched_names = List.map fst touched in
  if List.length touched_names <> List.length (List.sort_uniq String.compare touched_names) then
    Tool_failure.invalid_argument "a batch cannot edit or move the same theory twice, or chain moves";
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
  let touched_name name = List.mem (Theory_name.to_string name) touched_names in
  let root = Unix.realpath environment.root in
  let parsed = List.map (fun (name, (_, _, _, proposed, _)) -> name, Theory_syntax.parse proposed) proposals in
  check_structure ~root ~touched:touched_names ~removed parsed;
  check_style ~root proposals;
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
  let index = if dependants || removed_roots <> [] then Some (Research_dependants.index ~poll environment.dependants ~root)
    else None in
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
    match joined_edit name with
    | Some (_ :: _, ({checked = Some checked; _} : Theory_loader.entry)) -> partial_documentation checked warnings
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
      | Ok _ -> Research_commit.unverified_failure ()) unverified;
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
    |> List.filter (fun (key, _) -> not (List.mem key touched_names))
    |> List.sort (fun (left, _) (right, _) -> String.compare left right) |> List.map snd in
  (* Every break is collected before the edit is refused. *)
  let broken = ref [] in
  let broke name diagnostic reason = broken := (name, diagnostic, reason) :: !broken in
  let edits = List.map2 (fun (file : file) -> function
      | Either.Left (name, (before, existed, after, proposed, move_from)) ->
          let complete, diagnostic = match outcome name with
            | Ok _ -> true, None
            | Error (diagnostic, Some prefix) when later name (before, existed, after, proposed, move_from) ->
                if already_failing previous name diagnostic prefix then false, Some diagnostic
                else (broke name diagnostic "the edit makes a later command fail in"; false, Some diagnostic)
            | Error (diagnostic, _) -> raise (Diagnostic.Rejected diagnostic) in
          let text_file = match file.content with
            | Text_file path -> Some (path, Workspace.digest after)
            | Text _ | Replacements _ | Delete _ -> None in
          (* Every other warning, such as one about a statement's grade,
             leaves the edit appliable and is reported with it, as the
             library's validation will report it. *)
          let original = match move_from with
            | Some (_, source) -> Source.text source
            | None -> if existed then Source.text before else "" in
          let hints = hints proposed (outcome name) @ style_advice ~original proposed in
          let warnings = List.filter (fun warning -> not (Documentation.analysed warning)) (file_warnings proposed (outcome name)) in
          let joined = Option.map (fun (unjoined, _) ->
              {unjoined; unchecked_references = snd (documentation name proposed)}) (joined_edit name) in
          {existed; after; text_file; move_from; deletes = false; publication;
           verdict = {dependencies; importer_guard; complete; diagnostic; warnings; hints; joined};
           destination_installed = false; destination_sync = None; removal = Source_present;
           state = Prepared {base = before}; applications = Atomic.make 0}
      | Either.Right (_, source) ->
          {existed = true; after = ""; text_file = None; move_from = None; deletes = true; publication;
           verdict = {dependencies; importer_guard; complete = false; diagnostic = None; warnings = []; hints = [];
                      joined = None};
           destination_installed = false; destination_sync = None; removal = Source_present;
           state = Prepared {base = source}; applications = Atomic.make 0}) files entries in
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
          base edit, edit.state, edit.destination_installed || edit.removal <> Source_present) in
      (match state with
       | Applied _ -> refuse "commit.applied" "this token was applied; prepare a fresh edit against the file as it is now"
       | Prepared _ | Refused _ when started ->
           refuse "commit.applied"
             "this token was applied in part; apply it again to resume it, or prepare a fresh edit against the files as they are now"
       | Prepared _ | Refused _ -> ());
      if edit.deletes then
        {uri = Source.uri before; version = None; base_digest = None; move_from = None; content = Delete (digest before)}
      else (
        if not edit.existed && Sys.file_exists (Workspace.path_of_uri (Source.uri before)) then
          destination_changed (Printf.sprintf "%s did not exist when the edit was prepared, but now does"
                                 (Source.uri before));
        Option.iter (text_file_unchanged environment) edit.text_file;
        {uri = Source.uri before; version = None;
         base_digest = (if edit.existed then Some (digest before) else None);
         move_from = Option.map (fun (_, source) -> {uri = Source.uri source; base_digest = digest source}) edit.move_from;
         content = Text edit.after})) edits in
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
   "hintsTruncated", J.Bool (List.length hints > List.length page)]

let hint_page (environment : Environment.t) token ~offset edit =
  let uri, hints = Mutex.protect environment.state_lock (fun () ->
      Source.uri (base edit), edit.verdict.hints) in
  let total = List.length hints in
  let next = if offset < total && total - offset > listed_hints then J.integer (offset + listed_hints) else J.Null in
  obj (["token", str token; "uri", str uri; "nextHintOffset", next]
       @ hints_fields ~offset ~limit:listed_hints hints)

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

let prepared_receipt ?(hint_limit = listed_hints) token edit =
  let before = base edit in
  obj (["token", str token; "uri", str (Source.uri before); "version", J.integer (Source.version before);
       "baseDigest", (if edit.existed then str (Workspace.digest (Source.text before)) else J.Null);
       "moveFrom", move_json edit; "textFile", text_file_json edit; "delete", J.Bool edit.deletes;
       "beforeBytes", J.integer (String.length (Source.text before)); "afterBytes", J.integer (String.length edit.after);
       "importable", J.Bool edit.verdict.complete; "diagnostic", diagnostic_json edit; "joined", joined_json edit;
       "warnings", J.Array (List.map Research_diagnostic.render edit.verdict.warnings); "status", str "prepared"]
       @ hints_fields ~offset:0 ~limit:hint_limit edit.verdict.hints)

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
  | Prepared _ when (edit.destination_installed && Option.is_some edit.move_from)
                    || (edit.deletes && edit.removal <> Source_present) -> Status.Partial
  | Prepared _ -> Status.Prepared
  | Applied _ -> Status.Applied
  | Refused _ -> Status.Refused

let status ?(hint_limit = listed_hints) token edit =
  obj (["token", str token;
       "status", str (Status.word (edit_status edit));
       "message", (match edit.state with Refused {reason; _} -> str reason | Prepared _ | Applied _ -> J.Null);
       "uri", str (Source.uri (base edit)); "importable", J.Bool edit.verdict.complete;
       "moveFrom", move_json edit; "delete", J.Bool edit.deletes; "sourceRemoved", J.Bool (edit.removal <> Source_present);
       "diagnostic", diagnostic_json edit; "saved", J.Bool (applied edit)]
       @ hints_fields ~offset:0 ~limit:hint_limit edit.verdict.hints)

let status_with_source ?hint_limit (environment : Environment.t) token ~include_source edit =
  Mutex.protect environment.state_lock (fun () ->
      let receipt = status ?hint_limit token edit in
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
       "edits", J.Array (List.map snd members); "atomic", J.Bool false]

(* An application changes a prepared edit's state, which status and refresh
   read. Applications of an edit are serialised by the workspace's commit
   lock (Research_commit.with_application); each change is made under the
   environment's state mutex, held only for the change, so that a reader
   never waits for an application's I/O. *)
let update (environment : Environment.t) change = Mutex.protect environment.state_lock change

(* Whether an application has begun to change the edit's files. *)
let started edit = edit.destination_installed || edit.removal <> Source_present

(* The verdicts the edits now rest on, read together, so that an application
   guards one verdict per edit even while another adopts a recheck's. *)
let current_verdicts environment edits = update environment (fun () -> List.map (fun edit -> edit.verdict) edits)

(* The members of a batch share one dependency list, the observations its
   whole check made, so each distinct list is verified once. *)
let distinct_dependencies verdicts =
  List.rev (List.fold_left (fun lists verdict ->
      if List.memq verdict.dependencies lists then lists else verdict.dependencies :: lists) [] verdicts)

let verify_dependencies (environment : Environment.t) lists =
  List.map (Research_observation.verify ~poll environment.workspace) lists

(* The base of an edit about to be applied, once its dependencies are
   checked: its destination is as prepared, and no editor holds unsaved work
   in the destination. The destination's current URI and version address
   it. *)
let current_base (environment : Environment.t) (edit : edit) ~refusal =
  let read, _ = Environment.disk_read environment in
  (* The text a textFile named is written as it was checked; a file that
     has changed since names other text, which was never checked. *)
  if not edit.destination_installed then Option.iter (text_file_unchanged environment) edit.text_file;
  let before = base edit in
  let name = Workspace.name_of_uri environment.workspace (Source.uri before) in
  if not (edit.deletes && edit.removal <> Source_present) then writable environment name;
  Option.iter (fun (source_name, source) ->
      match edit.removal with
      | Source_present ->
          writable environment source_name;
          (* Anything else means the source changed. *)
          (match[@warning "-4"] read source_name with
           | Ok actual when same_text source actual -> ()
           | _ -> refuse "commit.source_changed"
                    ("move source changed since preparation: " ^ Source.uri source))
      | Source_removed | Source_removal_synced ->
          (* Only a file that has gone is still consistent. *)
          (match[@warning "-4"] read source_name with
           | Error _ when not (Sys.file_exists (Workspace.path_of_uri (Source.uri source))) -> ()
           | _ -> refuse "commit.source_changed"
                    ("move source changed since preparation: " ^ Source.uri source))) edit.move_from;
  (* Anything else means the destination changed. *)
  match[@warning "-4"] read name with
  | Ok actual when edit.existed && same_text before actual -> actual
  | Error _ when edit.deletes && edit.removal <> Source_present
                 && not (Sys.file_exists (Workspace.path_of_uri (Source.uri before))) -> before
  | Error _ when not edit.existed && not (Sys.file_exists (Workspace.path_of_uri (Source.uri before))) -> before
  | Ok actual when (edit.destination_installed || Option.is_some edit.move_from) && Source.text actual = edit.after ->
      update environment (fun () -> edit.destination_installed <- true);
      before
  | _ -> destination_changed refusal

(* A staged edit's new text is durable in a temporary file beside its
   destination; installing it is one rename. *)
type staged = { staged_edit : edit; file : Research_commit.staged }

let stage (environment : Environment.t) edit =
  {staged_edit = edit;
   file = Research_commit.stage environment.workspace ~uri:(Source.uri (base edit)) ~existed:edit.existed edit.after}
let discard_staged staged = Research_commit.discard staged.file
let install (environment : Environment.t) staged =
  let edit = staged.staged_edit in
  let before = base edit in
  environment.before_install (Source.uri before);
  Research_commit.install environment.workspace staged.file ~before:(if edit.existed then Some (Source.text before) else None)
    ~after_install:(fun () ->
      update environment (fun () -> edit.destination_installed <- true; edit.destination_sync <- Some staged.file);
      environment.after_install (Source.uri before));
  update environment (fun () -> edit.destination_sync <- None)

let sync_destination environment edit =
  Option.iter (fun staged ->
      Research_commit.sync_install staged;
      update environment (fun () -> edit.destination_sync <- None)) edit.destination_sync

(* The file the edit removes: a move's source, or the file it deletes. *)
let removed_source (edit : edit) =
  match edit.move_from with
  | Some (_, source) -> Some source
  | None -> if edit.deletes then Some (base edit) else None

(* The importer guards of the edits about to be applied, from one scan of
   the root. Before the first change, the importer closure checked must still
   be the one beneath the root; after a partial application the batch itself
   may have changed that closure, so a resumed application keeps only the
   guards of the files it still changes. A theory that a pending move or
   deletion removes must still have no importer the batch leaves unchanged,
   since one may have appeared since preparation. The scan reads only the
   files changed since the last one; external writers do not take the lock,
   so they can still race it. *)
let guard_importers (environment : Environment.t) ~guard edits =
  let name source = Workspace.name_of_uri environment.workspace (Source.uri source) in
  let removed = List.filter_map (fun edit ->
      if edit.removal = Source_present then Option.map name (removed_source edit) else None) edits in
  let touched = List.concat_map (fun edit ->
      Theory_name.to_string (name (base edit)) ::
      Option.fold ~none:[] ~some:(fun source -> [Theory_name.to_string (name source)]) (removed_source edit)) edits in
  if removed <> [] || Option.is_some guard then (
    let index = Research_dependants.index ~poll environment.dependants ~root:(Unix.realpath environment.root) in
    Option.iter (fun guard ->
        if List.map Theory_name.to_string (Research_dependants.closure index guard.roots) <> guard.importers then
          refuse "commit.dependency_changed" "the importing theory set changed since preparation")
      guard;
    ensure_no_stranded_importers index ~removed ~touched)

(* The importer closure the verdicts were checked with, which an application
   that has begun to change files no longer guards. *)
let importer_guard edits verdicts =
  if List.exists started edits then None else List.find_map (fun verdict -> verdict.importer_guard) verdicts

(* A stale token's edits checked again against the workspace as it is now,
   as refreshing them checks them, with their importers when they were
   checked before: the verdict each edit would now rest on and the report
   on its importers. *)
type recheck = { verdicts : verdict list; report : J.t list; dependants : bool }

let recheck (environment : Environment.t) edits verdicts =
  let dependants = List.exists (fun verdict -> Option.is_some verdict.importer_guard) verdicts in
  let refreshed, report = refresh environment ~dependants edits in
  {verdicts = List.map (fun (edit : edit) -> edit.verdict) refreshed; report; dependants}

(* Whether a refusal says only that the token is stale. *)
let[@warning "-4"] stale = function
  | Tool_failure.Failed {code = "commit.dependency_changed"; _} -> true
  | _ -> false

(* What an application verified before waiting for the lock. *)
type prechecked =
  | Unverified  (* Nothing: the application resumes, or the lock decides. *)
  | Verified of Research_observation.t list list  (* The dependency lists, verified. *)
  | Rechecked of recheck  (* The edits, found stale, checked again. *)

(* Before waiting for the lock, the dependencies of edits that no
   application has begun are verified, reading the files changed since
   preparation, and the importer index is brought up to date, so that the
   same checks under the lock read only what changes meanwhile. A stale
   token applied alone is checked again here, without holding the lock, so
   that under the lock only what changes meanwhile need be checked once
   more. While another application of the token is running or waiting, whose
   outcome a retry must report, the checks under the lock decide. *)
let precheck (environment : Environment.t) edits =
  let pending, begun, verdicts = update environment (fun () ->
      List.filter (fun edit -> not (applied edit)) edits, List.exists started edits,
      List.map (fun edit -> edit.verdict) edits) in
  if pending = [] || begun then Unverified
  else
    let alone () = List.for_all (fun edit -> Atomic.get edit.applications = 1) edits in
    match
      let verified = verify_dependencies environment (distinct_dependencies verdicts) in
      guard_importers environment ~guard:(importer_guard edits verdicts) edits;
      verified
    with
    | verified -> Verified verified
    | exception failure when stale failure && alone () -> Rechecked (recheck environment edits verdicts)
    | exception Tool_failure.Failed _ when not (alone ()) -> Unverified

(* Under the lock, the guards of an application that has not begun to change
   files: what the edits' verdicts rest on must still hold on disk, and the
   importer closure must be the one checked. A stale token is checked again
   here, holding the lock, so that no other application changes what the
   check reads before the edits are published on it; the new verdicts are
   adopted, and a check that fails refuses the application as preparing
   would, leaving the token stale. A recheck made before the lock is
   published on while it still holds. A resumed application guards only
   that no pending removal strands an importer. Returns the recheck the
   application publishes on, if any. *)
let hold (environment : Environment.t) prechecked edits =
  if List.exists started edits then (guard_importers environment ~guard:None edits; None)
  else (
    let guard verdicts verified =
      ignore (verify_dependencies environment (Option.value verified ~default:(distinct_dependencies verdicts)));
      guard_importers environment ~guard:(importer_guard edits verdicts) edits in
    let again () =
      let rechecked = recheck environment edits (current_verdicts environment edits) in
      guard rechecked.verdicts None;
      rechecked in
    let rechecked = match prechecked with
      | Rechecked rechecked ->
          (match guard rechecked.verdicts None with
           | () -> Some rechecked
           | exception failure when stale failure -> Some (again ()))
      | Verified _ | Unverified ->
          let verified = match prechecked with Verified verified -> Some verified | Unverified | Rechecked _ -> None in
          match guard (current_verdicts environment edits) verified with
          | () -> None
          | exception failure when stale failure -> Some (again ()) in
    Option.iter (fun rechecked -> update environment (fun () ->
        List.iter2 (fun edit verdict -> edit.verdict <- verdict) edits rechecked.verdicts)) rechecked;
    rechecked)

(* What a fresh application's receipt says of the recheck it published on. *)
let rechecked_fields = function
  | None -> ["refreshed", J.Bool false]
  | Some rechecked ->
      ["refreshed", J.Bool true; "dependantsChecked", J.Bool rechecked.dependants; "dependants", J.Array rechecked.report]

(* Waiting for another application's lock observes the call's control, and
   tells a client awaiting the call that it is still alive. *)
let waiting () =
  let since = Deadline.start () and reported = ref 0 in
  fun () ->
    poll ();
    let elapsed = int_of_float (Deadline.elapsed since) in
    if elapsed >= !reported + 5 then (
      reported := elapsed;
      Mcp_server.report_progress
        (Printf.sprintf "graded_apply: waiting %d s for another application to this workspace" elapsed))

(* Every edit an application names counts it while it runs or waits. *)
let applying edits action =
  List.iter (fun edit -> Atomic.incr edit.applications) edits;
  Fun.protect ~finally:(fun () -> List.iter (fun edit -> Atomic.decr edit.applications) edits) action

let remove_source (environment : Environment.t) (edit : edit) = match removed_source edit with
  | None -> []
  | Some source ->
      (match edit.removal with
       | Source_removal_synced -> []
       | Source_removed ->
           Research_commit.sync_removal ~uri:(Source.uri source);
           update environment (fun () -> edit.removal <- Source_removal_synced);
           []
       | Source_present ->
           environment.before_install (Source.uri source);
           Research_commit.remove environment.workspace ~uri:(Source.uri source) ~before:(Source.text source)
             ~after_remove:(fun () ->
               update environment (fun () -> edit.removal <- Source_removed);
               environment.after_remove (Source.uri source));
           update environment (fun () -> edit.removal <- Source_removal_synced);
           [Source.uri source])

let edit_uris (edit : edit) =
  (if edit.deletes && edit.removal <> Source_present then [] else [Source.uri (base edit)]) @
  (match edit.move_from, edit.removal with
   | Some (_, source), Source_present -> [Source.uri source]
   | None, _ | Some _, (Source_removed | Source_removal_synced) -> [])

let recorded_files (edit : edit) =
  (if edit.destination_installed then [Source.uri (base edit), Some edit.after] else []) @
  (if edit.removal <> Source_present then
     Option.fold ~none:[] ~some:(fun source -> [Source.uri source, None]) (removed_source edit)
   else [])

let eventual_files (edit : edit) =
  (if edit.deletes then [] else [Source.uri (base edit), Some edit.after]) @
  Option.fold ~none:[] ~some:(fun source -> [Source.uri source, None]) (removed_source edit)

(* Failure to record is reported: a successful response promises a durable
   receipt. A retry with a live token attempts the record again. *)
let record (environment : Environment.t) ~key ~token ~status files =
  Research_commit.record environment.workspace ~key ~token ~status files

(* Only a successful application is replayed under its key. A refusal records
   the last attempt, and applying again attempts the write anew. *)
let apply (environment : Environment.t) ~token ~key edit =
  Research_commit.validate_record ~key ~token (eventual_files edit);
  applying [edit] @@ fun () ->
  let prechecked = precheck environment [edit] in
  Research_commit.with_application ~poll:(waiting ()) environment.workspace ~key ~token (fun () ->
      match edit.state with
      | Applied {key = previous; _} when previous <> key ->
          refuse "commit.key_conflict" "this token was already used with a different idempotency key"
      | Applied _ ->
          record environment ~key ~token ~status:"applied" (recorded_files edit);
          status token edit
      | Prepared _ | Refused _ ->
          (* A resumed application guards only the files it still changes. *)
          let rechecked = hold environment prechecked [edit] in
          let base = current_base environment edit ~refusal:"destination changed since preparation; prepare a fresh edit" in
          editor_writable ~applying:true environment (edit_uris edit);
          update environment (fun () -> edit.state <- Prepared {base});
          let staged = if edit.destination_installed || edit.deletes then None else Some (stage environment edit) in
          (try
             poll ();
             record environment ~key ~token ~status:"in_progress" (eventual_files edit);
             Option.iter (install environment) staged;
             sync_destination environment edit;
             ignore (remove_source environment edit)
           with exn ->
             Option.iter discard_staged staged;
             if started edit then record environment ~key ~token ~status:"partial" (recorded_files edit)
             else Research_commit.clear_record environment.workspace ~key;
             raise exn);
          update environment (fun () -> edit.state <- Applied {base; key});
          record environment ~key ~token ~status:"applied" (recorded_files edit);
          promote environment;
          obj (J.as_object (status token edit) @ rechecked_fields rechecked))

let apply_batch (environment : Environment.t) ~token ~key children =
  Research_commit.validate_record ~key ~token (List.concat_map (fun (_, edit) -> eventual_files edit) children);
  let edits = List.mapi (fun index (_, edit) -> edit, key ^ ":" ^ string_of_int index) children in
  (* Staging and installing a file write the file system, which can refuse
     them; any other exception there is a fault, never a member's refusal. *)
  let describe = function
    | Sys_error message -> Some message
    | Unix.Unix_error (error, operation, argument) ->
        Some ((if argument = "" then operation else argument ^ ": " ^ operation) ^ ": " ^ Unix.error_message error)
    | _ -> None in
  let refuse_member edit reason = update environment (fun () -> edit.state <- Refused {base = base edit; reason}) in
  (* Directories one staged file created may hold another's, so staged files
     are discarded latest first. *)
  let discard entries = List.iter (fun (_, _, staged) -> Option.iter discard_staged staged) (List.rev entries) in
  applying (List.map snd children) @@ fun () ->
  let prechecked = precheck environment (List.map snd children) in
  let rechecked = ref None in
  Research_commit.with_application ~poll:(waiting ()) environment.workspace ~key ~token (fun () ->
  let replaced, fault = begin
      List.iter (fun (edit, member_key) -> match applied_key edit with
          | Some previous when previous <> member_key ->
              refuse "commit.key_conflict" "this batch was already used with a different idempotency key"
          | _ -> ()) edits;
      let pending = List.filter (fun (edit, _) -> not (applied edit)) edits in
      (* A resumed batch guards only the files it still changes. *)
      if pending <> [] then rechecked := hold environment prechecked (List.map fst edits);
      let bases = List.map (fun (edit, _) ->
          current_base environment edit ~refusal:"batch destination changed; prepare a fresh batch") pending in
      editor_writable ~applying:true environment (List.concat_map (fun (edit, _) -> edit_uris edit) pending);
      List.iter2 (fun (edit, _) base -> update environment (fun () -> edit.state <- Prepared {base})) pending bases;
      let rec stage_all staged = function
        | [] -> Ok (List.rev staged)
        | (edit, member_key) :: rest ->
            match if edit.destination_installed || edit.deletes then None else Some (stage environment edit) with
            | entry -> stage_all ((edit, member_key, entry) :: staged) rest
            | exception exn ->
                discard (List.rev staged);
                match describe exn with Some message -> Error (edit, message) | None -> raise exn in
      match stage_all [] pending with
      | Error (edit, message) -> refuse_member edit message; [], None
      | Ok staged ->
          (try poll () with exn -> discard staged; raise exn);
          (try if staged <> [] then (
                 record environment ~key ~token ~status:"in_progress"
                   (List.concat_map (fun (edit, _) -> eventual_files edit) edits))
           with exn -> discard staged; raise exn);
          (* A refusal stops the batch at that file; any other exception is
             a fault, reported at the call's boundary once the files already
             replaced are recorded, and never as a refusal. *)
          let rec install_all replaced = function
            | [] -> List.rev replaced, None
            | ((edit, member_key, staged) :: _) as remaining ->
                let before = List.map fst (recorded_files edit) in
                let changed () = List.filter (fun uri -> not (List.mem uri before))
                    (List.map fst (recorded_files edit)) in
                match (Option.iter (install environment) staged;
                  sync_destination environment edit;
                  ignore (remove_source environment edit)) with
                | () -> update environment (fun () -> edit.state <- Applied {base = base edit; key = member_key});
                    install_all (List.rev_append (changed ()) replaced) (List.tl remaining)
                | exception exn ->
                    let backtrace = Printexc.get_raw_backtrace () in
                    discard remaining;
                    match describe exn with
                    | Some message ->
                        refuse_member edit message;
                        List.rev_append replaced (changed ()), None
                    | None ->
                        List.rev_append replaced (changed ()), Some (exn, backtrace) in
          install_all [] staged
  end in
  (* An in-flight application owns its captured edits even if the connection
     releases their handles meanwhile. Its receipt must still be recorded. *)
  let hint_limit = batch_hint_limit (List.length children) in
  let receipt = batch_receipt token (List.map (fun (member, edit) -> edit, status ~hint_limit member edit) children) in
  let files = List.concat_map (fun (edit, _) -> recorded_files edit) edits in
  if files <> [] then
    record environment ~key ~token ~status:(batch_status (List.map snd children)) files
  else Research_commit.clear_record environment.workspace ~key;
  promote environment;
  Option.iter (fun (exn, backtrace) -> Printexc.raise_with_backtrace exn backtrace) fault;
  (* A refused member fails the call, so that a client reading only whether
     it failed learns of the refusal; the members' receipts say which were
     applied and which refused. *)
  match List.filter_map (fun (_, edit) -> match edit.state with
      | Refused {reason; _} -> Some (Source.uri (base edit) ^ ": " ^ reason)
      | Prepared _ | Applied _ -> None) children with
  | [] -> obj (J.as_object receipt @ ["replaced", strings replaced] @ rechecked_fields !rechecked)
  | refusals ->
      let changed = match replaced with
        | [] -> "no file was changed"
        | uris -> "the files already changed stay so: " ^ String.concat ", " uris in
      raise (Tool_failure.Failed (Tool_failure.make ~retryable:true
        ~errors:(J.field "edits" J.as_array receipt) "commit.refused"
        (Printf.sprintf "the batch was refused at %s; %s; once the cause is removed, apply again with the \
                         same idempotency key, which resumes the batch at the refused member"
           (String.concat "; " refusals) changed))))

let replay (environment : Environment.t) ~token ~key ~unknown =
  match Research_commit.recorded environment.workspace ~key with
  | Some (recorded, status, files) when recorded = token ->
      obj ["token", str token; "status", str status; "replayed", J.Bool true; "replaced", J.Array [];
           "edits", J.Array files]
  | Some _ -> refuse "commit.key_conflict" "this idempotency key was already used to apply another edit"
  | None -> raise unknown
