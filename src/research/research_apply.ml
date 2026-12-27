[@@@warning "+4"]

(** Applying prepared edits; see the interface. *)
open Graded
open Research_edits
module J = Graded_wire.Json
module Environment = Research_environment

let obj fields = J.Object fields
let str text = J.String text
let strings texts = J.Array (List.map str texts)
let refuse code message = Tool_failure.fail code message

(* An application changes a prepared edit's state, which status and refresh
   read. Applications of an edit are serialised by the workspace's commit
   lock (Research_commit.with_application); each change is made under the
   environment's state mutex, held only for the change, so that a reader
   never waits for an application's I/O. *)
let update (environment : Environment.t) change = Mutex.protect environment.state_lock change

(* Whether an application has begun to change the edit's files. *)
let started edit = installed edit || edit.removal <> Source_present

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
(* The base of an edit whose files are not named as the session's theories
   are: a library's manifest, or a theory moved to the root of a library the
   batch creates, read by path. The destination must still be as prepared,
   or already hold the new text; a move source must still hold its text, or
   be gone once removed. *)
let current_file_base (environment : Environment.t) (edit : edit) ~refusal =
  if not (installed edit) then Option.iter (text_file_unchanged environment) edit.text_file;
  let before = base edit in
  let path = Workspace.path_of_uri (Source.uri before) in
  Option.iter (fun (_, source) ->
      let source_path = Workspace.path_of_uri (Source.uri source) in
      match[@warning "-4"] edit.removal, Workspace.read_path source_path with
      | Source_present, Ok actual when same_text source actual -> ()
      | (Source_removed | Source_removal_synced), Error _ when not (Sys.file_exists source_path) -> ()
      | _ -> refuse Commit_source_changed ("move source changed since preparation: " ^ Source.uri source)) edit.move_from;
  match[@warning "-4"] Workspace.read_path path with
  | Ok actual when edit.existed && not (installed edit) && same_text before actual -> actual
  | Error _ when not edit.existed && not (Sys.file_exists path) -> before
  | Ok actual when (installed edit || Option.is_some edit.move_from) && Source.text actual = edit.after ->
      update environment (fun () -> if not (installed edit) then edit.destination <- Destination_installed);
      before
  | _ -> destination_changed refusal

let current_base (environment : Environment.t) (edit : edit) ~refusal =
  match edit.kind with
  | Manifest | Relocation -> current_file_base environment edit ~refusal
  | Theory_file ->
  let read, _ = Environment.disk_read environment in
  (* The text a textFile named is written as it was checked; a file that
     has changed since names other text, which was never checked. *)
  if not (installed edit) then Option.iter (text_file_unchanged environment) edit.text_file;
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
           | _ -> refuse Commit_source_changed
                    ("move source changed since preparation: " ^ Source.uri source))
      | Source_removed | Source_removal_synced ->
          (* Only a file that has gone is still consistent. *)
          (match[@warning "-4"] read source_name with
           | Error _ when not (Sys.file_exists (Workspace.path_of_uri (Source.uri source))) -> ()
           | _ -> refuse Commit_source_changed
                    ("move source changed since preparation: " ^ Source.uri source))) edit.move_from;
  (* Anything else means the destination changed. *)
  match[@warning "-4"] read name with
  | Ok actual when edit.existed && same_text before actual -> actual
  | Error _ when edit.deletes && edit.removal <> Source_present
                 && not (Sys.file_exists (Workspace.path_of_uri (Source.uri before))) -> before
  | Error _ when not edit.existed && not (Sys.file_exists (Workspace.path_of_uri (Source.uri before))) -> before
  | Ok actual when (installed edit || Option.is_some edit.move_from) && Source.text actual = edit.after ->
      update environment (fun () -> if not (installed edit) then edit.destination <- Destination_installed);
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
  Research_commit.install staged.file ~before:(if edit.existed then Some (Source.text before) else None)
    ~after_install:(fun () ->
      update environment (fun () -> edit.destination <- Destination_unsynced staged.file);
      environment.after_install (Source.uri before));
  update environment (fun () -> edit.destination <- Destination_installed)

let sync_destination environment edit = match edit.destination with
  | Destination_unsynced staged ->
      Research_commit.sync_install staged;
      update environment (fun () -> edit.destination <- Destination_installed)
  | Destination_pending | Destination_installed -> ()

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
  (* A manifest names no theory, and a relocation removes none. *)
  let edits = List.filter (fun edit -> match edit.kind with Theory_file -> true | Manifest | Relocation -> false) edits in
  let removed = List.filter_map (fun edit ->
      if edit.removal = Source_present then Option.map name (removed_source edit) else None) edits in
  let touched = List.concat_map (fun edit ->
      Theory_name.to_string (name (base edit)) ::
      Option.fold ~none:[] ~some:(fun source -> [Theory_name.to_string (name source)]) (removed_source edit)) edits in
  if removed <> [] || Option.is_some guard then (
    let index = Research_dependants.index ~poll environment.dependants ~roots:(Environment.index_roots environment) in
    Option.iter (fun guard ->
        if List.map Theory_name.to_string (Research_dependants.closure index guard.roots) <> guard.importers then
          refuse Commit_dependency_changed "the importing theory set changed since preparation")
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
  | Tool_failure.Failed {code = Commit_dependency_changed; _} -> true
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
           Research_commit.remove ~uri:(Source.uri source) ~before:(Source.text source)
             ~after_remove:(fun () ->
               update environment (fun () -> edit.removal <- Source_removed);
               environment.after_remove (Source.uri source));
           update environment (fun () -> edit.removal <- Source_removal_synced);
           [Source.uri source])

(* The directories that removing the edits' sources left empty, once every
   file of the application is written and removed. A source already removed
   by an earlier attempt is named again, so that a retry finishes the
   cleanup. *)
let remove_directories (environment : Environment.t) edits =
  Research_commit.remove_empty_directories environment.workspace
    ~uris:(List.filter_map (fun (edit : edit) ->
        if edit.removal = Source_present then None else Option.map Source.uri (removed_source edit)) edits)

let edit_uris (edit : edit) =
  (if edit.deletes && edit.removal <> Source_present then [] else [Source.uri (base edit)]) @
  (match edit.move_from, edit.removal with
   | Some (_, source), Source_present -> [Source.uri source]
   | None, _ | Some _, (Source_removed | Source_removal_synced) -> [])

let recorded_files (edit : edit) =
  (if installed edit then [Source.uri (base edit), Some edit.after] else []) @
  (if edit.removal <> Source_present then
     Option.fold ~none:[] ~some:(fun source -> [Source.uri source, None]) (removed_source edit)
   else [])

(* Each file an application of the edit leaves as it intends, with its text
   before and after, [None] for an absent file: a destination already
   installed and a source already removed are at their intended state. *)
let intended_files (edit : edit) =
  let destination = base edit in
  (if edit.deletes then []
   else
     let before = if installed edit then Some edit.after
       else if edit.existed then Some (Source.text destination) else None in
     [Source.uri destination, before, Some edit.after]) @
  Option.fold ~none:[] ~some:(fun source ->
      [Source.uri source, (if edit.removal = Source_present then Some (Source.text source) else None), None])
    (removed_source edit)

(* Failure to record is reported: a successful response promises a durable
   receipt. A retry with a live token attempts the record again. *)
let record (environment : Environment.t) ~key ~token ~status files =
  Research_commit.record environment.workspace ~key ~token ~status files

let record_intent (environment : Environment.t) ~key ~token edits =
  Research_commit.record_intent environment.workspace ~key ~token (List.concat_map intended_files edits)

(* A batch that changes the libraries writes its files into the libraries it
   proposed, which the session takes while the batch is applied, holding the
   commit lock and after its guards, so that a destination in the root of a
   library it creates can be made. Whatever the application does, the
   session's libraries are then read again from disk, which holds the
   proposed ones once every file is written. *)
let with_proposed_libraries (environment : Environment.t) edits action =
  match environment.libraries, List.find_map (fun edit -> edit.libraries) edits with
  | Some libraries, Some proposed ->
      Fun.protect ~finally:(fun () ->
          match Library.refresh libraries with
          | Ok () -> ()
          | Error message ->
              Stderr_line.print ("graded_mcp: the libraries could not be read again after an application: " ^ message))
        (fun () -> Library.adopt libraries proposed; action ())
  | None, _ | _, None -> action ()

(* Only a successful application is replayed under its key. A refusal records
   the last attempt, and applying again attempts the write anew. *)
let apply ?hint_scope (environment : Environment.t) ~token ~key edit =
  committing @@ fun () ->
  Research_commit.validate_record ~key ~token (intended_files edit);
  applying [edit] @@ fun () ->
  let prechecked = precheck environment [edit] in
  Research_commit.with_application ~poll:(waiting ()) environment.workspace ~key ~token (fun () ->
      match edit.state with
      | Applied {key = previous; _} when previous <> key ->
          refuse Commit_key_conflict "this token was already used with a different idempotency key"
      | Applied _ ->
          record environment ~key ~token ~status:"applied" (recorded_files edit);
          status ?hint_scope token edit
      | Prepared _ | Refused _ ->
          (* A resumed application guards only the files it still changes. *)
          let rechecked = hold environment prechecked [edit] in
          with_proposed_libraries environment [edit] @@ fun () ->
          let base = current_base environment edit ~refusal:"destination changed since preparation; prepare a fresh edit" in
          editor_writable ~applying:true environment (edit_uris edit);
          update environment (fun () -> edit.state <- Prepared {base});
          let staged = if installed edit || edit.deletes then None else Some (stage environment edit) in
          let directories = try
             poll ();
             record_intent environment ~key ~token [edit];
             Option.iter (install environment) staged;
             sync_destination environment edit;
             ignore (remove_source environment edit);
             remove_directories environment [edit]
           with exn ->
             Option.iter discard_staged staged;
             if started edit then record environment ~key ~token ~status:"partial" (recorded_files edit)
             else Research_commit.clear_record environment.workspace ~key;
             raise exn in
          update environment (fun () -> edit.state <- Applied {base; key});
          record environment ~key ~token ~status:"applied" (recorded_files edit);
          promote environment;
          obj (J.as_object (status ?hint_scope token edit) @ ["removedDirectories", strings directories]
               @ rechecked_fields rechecked))

let apply_batch ?hint_scope (environment : Environment.t) ~token ~key children =
  committing @@ fun () ->
  Research_commit.validate_record ~key ~token (List.concat_map (fun (_, edit) -> intended_files edit) children);
  let edits = List.mapi (fun index (_, edit) -> edit, key ^ ":" ^ string_of_int index) children in
  (* Staging and installing a file write the file system, which can refuse
     them, and installing a destination or removing a move source refuses
     one that changed meanwhile; any other exception there is a fault, never
     a member's refusal. *)
  let describe = function
    | Research_commit.Refused refusal -> Some (Research_commit.describe refusal)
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
              refuse Commit_key_conflict "this batch was already used with a different idempotency key"
          | _ -> ()) edits;
      let pending = List.filter (fun (edit, _) -> not (applied edit)) edits in
      (* A resumed batch guards only the files it still changes. *)
      if pending <> [] then rechecked := hold environment prechecked (List.map fst edits);
      with_proposed_libraries environment (List.map fst edits) @@ fun () ->
      let bases = List.map (fun (edit, _) ->
          current_base environment edit ~refusal:"batch destination changed; prepare a fresh batch") pending in
      editor_writable ~applying:true environment (List.concat_map (fun (edit, _) -> edit_uris edit) pending);
      List.iter2 (fun (edit, _) base -> update environment (fun () -> edit.state <- Prepared {base})) pending bases;
      let rec stage_all staged = function
        | [] -> Ok (List.rev staged)
        | (edit, member_key) :: rest ->
            match if installed edit || edit.deletes then None else Some (stage environment edit) with
            | entry -> stage_all ((edit, member_key, entry) :: staged) rest
            | exception exn ->
                discard (List.rev staged);
                match describe exn with Some message -> Error (edit, message) | None -> raise exn in
      match stage_all [] pending with
      | Error (edit, message) -> refuse_member edit message; [], None
      | Ok staged ->
          (try poll () with exn -> discard staged; raise exn);
          (try if staged <> [] then (
                 record_intent environment ~key ~token (List.map fst edits))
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
  (* Directories are removed only after every write and removal of the
     batch, so that one a member's destination occupies remains; a failure
     there is reported as a fault once the receipt is recorded. *)
  let directories, fault = match remove_directories environment (List.map fst edits) with
    | directories -> directories, fault
    | exception exn ->
        let backtrace = Printexc.get_raw_backtrace () in
        [], (match fault with Some _ -> fault | None -> Some (exn, backtrace)) in
  (* An in-flight application owns its captured edits even if the connection
     releases their handles meanwhile. Its receipt must still be recorded. *)
  let hint_limit = batch_hint_limit (List.length children) in
  let receipt = batch_receipt token (List.map (fun (member, edit) -> edit, status ?hint_scope ~hint_limit member edit) children) in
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
  | [] -> obj (J.as_object receipt @ ["replaced", strings replaced; "removedDirectories", strings directories]
               @ rechecked_fields !rechecked)
  | refusals ->
      let changed = match replaced with
        | [] -> "no file was changed"
        | uris -> "the files already changed stay so: " ^ String.concat ", " uris in
      raise (Tool_failure.Failed (Tool_failure.make ~retryable:true
        ~errors:(J.field "edits" J.as_array receipt) Commit_refused
        (Printf.sprintf "the batch was refused at %s; %s; once the cause is removed, apply again with the \
                         same idempotency key, which resumes the batch at the refused member"
           (String.concat "; " refusals) changed))))

(* Holding the commit lock, an intent found is no application under way but
   one interrupted before its end was recorded, as when the server ended
   during it; the files show how far it went. *)
let replay (environment : Environment.t) ~token ~key ~unknown =
  let workspace = environment.workspace in
  committing @@ fun () ->
  Research_commit.with_application ~poll:(waiting ()) workspace ~key ~token (fun () ->
      let replayed status files =
        obj ["token", str token; "status", str status; "replayed", J.Bool true; "replaced", J.Array [];
             "edits", J.Array files] in
      match Research_commit.recorded workspace ~key with
      | Some (recorded, "in_progress", files) when recorded = token ->
          let outcomes = List.map (J.field "status" J.as_string) files in
          if List.mem "unknown" outcomes then
            raise (Tool_failure.Failed (Tool_failure.make ~errors:files Commit_indeterminate
              "an earlier application of this token under this key was interrupted before its end was recorded, as \
               when the server ended during it, and the files marked unknown hold neither their text before it nor \
               the text it intended; read them, prepare the intended edit again with graded_commit against their \
               current content, which compares digests, and apply the new token under a new idempotency key"))
          else if List.for_all (( = ) "not_applied") outcomes then (
            (* It changed nothing, so its key is free, as after any attempt
               that changes no file. *)
            Research_commit.clear_record workspace ~key;
            raise unknown)
          else (
            let status = if List.for_all (( = ) "applied") outcomes then "applied" else "partial" in
            Research_commit.settle workspace ~key ~status;
            replayed status files)
      | Some (recorded, status, files) when recorded = token -> replayed status files
      | Some _ -> refuse Commit_key_conflict "this idempotency key was already used to apply another edit"
      | None -> raise unknown)
