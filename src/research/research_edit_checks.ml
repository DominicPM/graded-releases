[@@@warning "+4"]

(** Policy checks of a source proposal; see the interface. *)
open Graded
module J = Graded_wire.Json
module Environment = Research_environment

let obj fields = J.Object fields
let str text = J.String text
let strings texts = J.Array (List.map str texts)
let refuse code message = Tool_failure.fail code message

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
  Tool_failure.Failed (Tool_failure.make Commit_breaks ~diagnostic:(Research_diagnostic.render first) (listed ^ unchecked))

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
  Tool_failure.Failed (Tool_failure.make Commit_errors ~diagnostic:(Research_diagnostic.render first) ~errors:entries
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
  Tool_failure.Failed (Tool_failure.make Commit_documentation ~diagnostic:(Research_diagnostic.render first) ~errors:entries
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
          Some (Diagnostic.information ~code:Diagnostic.Style_advice ~phase:Diagnostic.Parsing range message)) (keyed text)

(* How slowly the edited file checked, from the timings its check measured:
   the receipt's summary and the hints that say what to do. A check that
   measured nothing, because its commands were not run here, says nothing;
   neither does one within the limits. Like hints, it never refuses the
   edit. *)
let slow_advice name (proposed : Source.t) outcome =
  let limits = Slow_proof.limits () in
  let report = match outcome with
    | Ok (entry : Theory_loader.entry) -> Option.map (Slow_proof.of_checked ~limits) entry.checked
    | Error (_, prefix) -> Option.map (Slow_proof.of_prefix ~limits) prefix in
  match report with
  | Some report when report.declarations <> [] || Option.is_some report.theory ->
      Research_slow.entries ~theory:name ~uri:(Source.uri proposed) limits report,
      Slow_proof.diagnostics ~limits proposed report
  | Some _ | None -> [], []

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
          refuse Commit_structure (Printf.sprintf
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
      raise (Tool_failure.Failed (Tool_failure.make Commit_style ~errors:entries (Printf.sprintf
          "the edit introduces %d style %s:\n%s\nEach file's replacements, applied after the edit's own, correct \
           those marked; the rest need judgement." count (if count = 1 then "finding" else "findings")
          (String.concat "\n" lines))))))
