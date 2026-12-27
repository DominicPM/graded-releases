[@@@warning "+4"]

(** The branch algebra of private research; see the interface. *)
open Graded
module J = Graded_wire.Json
module Environment = Research_environment

type kind = Foundation | Pinned of string | Combined | Captured

type pin = {name : Theory_name.t; uri : string; digest : string}

type context = {
  kind : kind;
  theory : Theory.t;
  anchor : Theory.t;
  imports : string list;
  sources : pin list;
  declarations : string list;
  origin : (Source.t * int) option;
  warnings : Diagnostic.t list;
  footprint : Research_handles.share list;
}

type branch = {
  context : context;
  declaration : string;
  prepared : Theory_document.prepared option;
  local_claim : (Proof_check.claim * string option * branch) option;
  resume : (Source.range * string) option;
  state : Proof_check.continuation;
  commands : string list;
  theorem : Kernel.thm option;
  result : context option;
  parent : string option;
  trace : Search_control.event list;
  profile : J.t option;
  warnings : Diagnostic.t list;
  lineage : Diagnostic.t list;
}

let obj fields = J.Object fields
let str text = J.String text
let strings texts = J.Array (List.map str texts)
let refuse code message = Tool_failure.fail code message
let unwrap = Environment.unwrap

(* The private theory a context of combined imports is checked in. *)
let research = Theory_name.of_string "Research"

let outcome branch = match branch.result with Some context -> context | None -> branch.context

let pin (name, source) = {name; uri = Source.uri source; digest = Workspace.digest (Source.text source)}

(* Estimates of what a context or branch retains beyond the text it was
   given, from the live heap that opening contexts over the library and
   proving small lemmas in them leaves: a joined theory's private indexes
   take some hundreds of bytes for each fact it joins, and a checked
   declaration some hundreds for each byte of its text. *)
let fact_bytes = 256
let text_bytes = 256
let context_bytes = 16 * 1024
let branch_bytes = 8 * 1024
let goal_bytes = 2 * 1024
let profile_bytes = 16 * 1024 * 1024

let reflection_bytes theory = Reflection_registry.reserved_bytes (Theory.reflections theory)
let fact_count theory = List.length (Theory.fact_index theory)

(* What a context's theory retains that [before], the theory it was made
   from, did not: its declarations of [text] and the reflections they
   registered. *)
let extension_part ~before ~after text =
  Research_handles.part ~bytes:(text_bytes * String.length text + max 0 (reflection_bytes after - reflection_bytes before))

(* The same nesting bound applies to live claims and their replay recipes.
   A child owns its parent even after that parent's handle has been released. *)
let claim_limit = 128

let claim_depth branch =
  let rec count depth branch =
    Work_budget.step ();
    match branch.local_claim with
    | None -> depth
    | Some (_, _, parent) -> count (depth + 1) parent in
  count 0 branch

(* Three words for a list cell, one for the string header and one for
   string padding; shared strings may be conservatively charged twice. *)
let entry_bytes = 5 * (Sys.word_size / 8)

(* Charge list entries as well as text: even an empty experiment owns its
   command entry. This accounts replay payloads, not the kernel proof graph. *)
let retained_text_bytes branch =
  let texts size values = List.fold_left (fun size text ->
      Work_budget.step (); size + String.length text + entry_bytes) size values in
  let rec ancestry depth size branch =
    Work_budget.step ();
    if depth > claim_limit then refuse Branch_claim_limit "scoped claim nesting exceeds 128";
    let size = texts (size + String.length branch.declaration + entry_bytes) branch.commands in
    let size = Option.fold ~none:size ~some:(fun (_, prefix) -> size + String.length prefix) branch.resume in
    match branch.local_claim with
    | None -> size
    | Some (_, _, parent) -> ancestry (depth + 1) size parent in
  ancestry 0 0 branch

let retained_bytes branch =
  let trace = List.fold_left (fun bytes (event : Search_control.event) ->
      Work_budget.step (); bytes + String.length event.engine + String.length event.message + 2 * entry_bytes) 0 branch.trace in
  let profile = match branch.profile with
    | None -> 0
    | Some profile -> (try J.retained_bytes ~poll:Work_budget.step ~max_bytes:profile_bytes profile
                       with J.Unencodable _ -> profile_bytes) in
  branch_bytes + goal_bytes * List.length (Proof_check.pending branch.state) + retained_text_bytes branch + trace + profile

let language branch = Proof_check.language branch.state

let fresh context ~declaration ~state = {
  context; declaration; prepared = None; local_claim = None; resume = None; state;
  commands = []; theorem = None; result = None; parent = None; trace = []; profile = None; warnings = []; lineage = [];
}

(* The agent's text, checked within a scratch theory or a proof block. *)
let document (input : Research_diagnostic.input) =
  Theory_syntax.parse (Research_diagnostic.input {input with before = "theory Research where\n\n" ^ input.before;
                                                             after = input.after ^ "\n"})
  |> Result.map_error Theory_syntax.summary |> unwrap
let proof (input : Research_diagnostic.input) =
  Proof_text.parse (Source.whole (Research_diagnostic.input {input with before = "proof -\n" ^ input.before;
                                                                         after = input.after ^ "\nqed"})) |> unwrap
let commands_of (input : Research_diagnostic.input) = input.before ^ input.text ^ input.after
let checked_source_size texts =
  let remaining = ref (1024 * 1024) in
  List.iter (fun text ->
      if String.length text + 2 > !remaining then
        refuse Response_unencodable "the materialized source exceeds 1 MiB; publish smaller declarations";
      remaining := !remaining - String.length text - 2) texts

let proof_source branch =
  let opening = match branch.resume with None -> "proof -" | Some (_, prefix) -> prefix in
  checked_source_size (opening :: branch.commands);
  opening ^ "\n" ^ String.concat "\n" branch.commands ^ "\nqed"
let declaration_source branch = branch.declaration ^ "\n" ^ proof_source branch

let by_name (a : pin) (b : pin) = String.compare (Theory_name.to_string a.name) (Theory_name.to_string b.name)

(* Declarations are checked as the continuation of a source file: an import
   among them joins its theory into the context, loaded through [load] from
   [reading], before the import command itself opens or aliases it. The
   prelude joins with the first import of a context that does not have it,
   as a source file's first import brings it. *)
let extend_with ?(argument = "declarations") ~reading ~load context text =
  let control = Environment.active_control () in
  let parsed = document (Research_diagnostic.agent_text argument text) in
  let context = match parsed.imports with
    | [] -> context
    | imports ->
        let theories, read = load (Environment.with_prelude reading context.theory
            (List.map (fun (import : Theory_syntax.import) -> import.path) imports)) in
        let read = List.map pin read in
        (* A source changed since the context was opened is checked afresh,
           and that check cannot be joined with the one the context holds. *)
        let changed = List.filter_map (fun (fresh : pin) ->
            match List.find_opt (fun (known : pin) -> Theory_name.to_string known.name = Theory_name.to_string fresh.name) context.sources with
            | Some old when old.digest <> fresh.digest -> Some (Theory_name.to_string fresh.name)
            | _ -> None) read in
        let theory = try Theory.join ?control context.theory theories with
          | Graded.Refusal.Refused {reason = message; _} when changed <> [] ->
              refuse Context_stale (message ^ "; this context was opened before " ^ String.concat ", " changed
                        ^ " changed, so open a new context to import " ^ String.concat ", "
                          (List.map (fun (import : Theory_syntax.import) -> Theory_name.to_string import.path) imports)) in
        (* The join's own indexes, for each fact it adds. *)
        let joined = Research_handles.part ~bytes:(fact_bytes * max 0 (fact_count theory - fact_count context.theory)) in
        {context with theory; sources = List.sort_uniq by_name (read @ context.sources);
                      footprint = context.footprint @ [joined]} in
  (* A name read as a variable where a constant was meant is reported to the
     request as it is read, besides with the result, as source checking does
     for its command. *)
  let theory, warnings = List.fold_left (fun (theory, warnings) command ->
      let result = Theory_document.execute ~observe:false ?control ~on_warning:Environment.warn theory command |> unwrap in
      result.theory, warnings @ result.warnings) (context.theory, []) parsed.commands in
  {context with theory; declarations = context.declarations @ [text]; warnings;
                footprint = context.footprint @ [extension_part ~before:context.theory ~after:theory text]}

let extend environment ?argument context text =
  let reading = Environment.captured_read environment in
  extend_with ?argument ~reading ~load:(Environment.load_through environment reading) context text

(* The theory a context of this kind opens, over [imports] loaded through
   [reading], the sources they were read from, and what the theory retains
   beyond the authority's checks. A theory of the workspace
   comes as the loader checked it, over the prelude. A context combining
   imports is a private theory outside the prelude, so it is checked over
   the prelude as well, which none of the imports exports; it is shared
   with every live context combining the same checks. The foundation
   alone is the foundation. A capture's theory is the source's own, and is
   not opened here. *)
let opened (environment : Environment.t) reading kind imports =
  let requested = List.map (fun name -> Theory_name.namespace (Theory_name.of_string name)) imports in
  let loaded = match kind with
    | Combined -> Environment.with_prelude reading environment.base requested
    | Foundation | Pinned _ | Captured -> requested in
  let imported, sources = Environment.load_through environment reading loaded in
  let sources = List.map pin sources in
  let own theory = Research_handles.part ~bytes:(context_bytes + reflection_bytes theory) in
  match kind, imported with
  | Combined, _ ->
      let theory, share = Environment.combine environment ~opened:imports (List.combine loaded imported) (fun () ->
          let theory = Theory.import ?control:(Environment.active_control ()) ~workspace:(Environment.workspace environment)
              ~name:research environment.base imported in
          let theory = Environment.open_imports theory imports in
          theory, context_bytes + fact_bytes * fact_count theory + reflection_bytes theory) in
      theory, sources, [share]
  | Pinned _, [theory] -> let theory = Environment.open_imports theory imports in theory, sources, [own theory]
  | (Foundation | Pinned _ | Captured), _ ->
      let theory = Environment.open_imports environment.base imports in theory, sources, [own theory]

let open_context (environment : Environment.t) ?theory ?imports ?declarations () =
  let base_name = Theory_name.to_string (Theory.name environment.base) in
  let kind, names = match theory, imports with
    | Some _, Some _ -> Tool_failure.invalid_argument "supply theory or imports, not both"
    | _, Some imports -> Combined, imports
    | Some name, None when name <> base_name -> Pinned name, [name]
    | _, None -> Foundation, [] in
  let imports = List.filter (fun name -> name <> base_name) names in
  let theory, sources, footprint = opened environment (Environment.captured_read environment) kind imports in
  let context = {kind; theory; anchor = theory; imports; sources; declarations = []; origin = None; warnings = []; footprint} in
  Option.fold ~none:context ~some:(extend environment context) declarations

let formulate ?(argument = "declaration") context declaration =
  let control = Environment.active_control () in
  let parsed = document {argument; before = ""; text = declaration; after = "\nproof -\nqed"} in
  let command = match parsed.commands with
    | [command] -> command
    | _ -> Tool_failure.invalid_argument "formulate expects one declaration without a proof" in
  let prepared = Theory_document.prepare ?control context.theory command |> unwrap in
  {(fresh context ~declaration ~state:(Theory_document.continuation prepared)) with
   prepared = Some prepared; warnings = Theory_document.warnings prepared; lineage = Theory_document.warnings prepared}

let formulate_local ?(argument = "declaration") ?handle parent declaration =
  if Option.is_some parent.theorem then refuse Branch_proved "cannot fork a completed proof";
  if claim_depth parent >= claim_limit then
    refuse Branch_claim_limit "scoped claim nesting exceeds 128; finish or compose an existing claim before opening another";
  let theory = (outcome parent).theory in
  let on_occurrences, warnings = Theory_document.watch ~on_warning:Environment.warn theory in
  List.iter Environment.warn parent.lineage;
  let claim = Proof_check.fork ?control:(Environment.active_control ()) ~on_occurrences parent.state
      (proof {argument; before = ""; text = declaration; after = "\nproof -\nqed"}) |> unwrap in
  let warnings = warnings () in
  {(fresh parent.context ~declaration ~state:(Proof_check.claim_continuation claim)) with
   local_claim = Some (claim, handle, parent); warnings; lineage = parent.lineage @ warnings}

let claim_parent branch = Option.map (fun (_, handle, parent) -> handle, parent) branch.local_claim

let branch_scope branch =
  if Option.is_some branch.prepared then "declaration"
  else if Option.is_some branch.local_claim then "local_claim" else "proof_block"

let status branch = str (if Option.is_some branch.theorem then "proved" else "open")
let grade branch = Option.fold ~none:J.Null ~some:(fun th -> Query_result.grade_json (Kernel.grade th)) branch.theorem

let receipt id branch =
  obj ["branch", str id; "scope", str (branch_scope branch); "status", status branch;
       "goalCount", J.integer (List.length (Proof_check.pending branch.state));
       "grade", grade branch;
       "hypothesisCount", Option.fold ~none:J.Null ~some:(fun th -> J.integer (List.length (Kernel.hypotheses th))) branch.theorem]

let summary ?(full = false) id branch =
  let trace = "trace", J.Array (List.map (fun (e : Search_control.event) ->
      obj ["engine", str e.engine; "message", str e.message]) branch.trace) in
  let trace = match branch.profile with
    | None -> [trace]
    | Some profile -> [trace; "profile", profile] in
  if not full then obj (J.as_object (receipt id branch) @ trace) else
  let view, goals = Proof_check.observe branch.state in
  obj (["branch", str id; "parent", Option.fold ~none:J.Null ~some:str branch.parent;
    "scope", str (branch_scope branch); "status", status branch;
    "goals", Query_result.goals_json (Queries.rendered_goals Plain view.language goals);
    "context", Query_result.context_json (Queries.rendered_context Plain view.language view);
    "grade", grade branch;
    "hypotheses", Option.fold ~none:(J.Array []) ~some:(fun th ->
        strings (List.map (Printer.string_of_term (Printer.options (Theory.syntax branch.context.theory))) (Kernel.hypotheses th))) branch.theorem]
    @ trace)

let describe_context id context =
  obj ["context", str id; "theory", str (Theory_name.to_string (Theory.name context.theory));
       "declarationCount", J.integer (List.length context.declarations);
       "factCount", J.integer (List.length (Theory.fact_index context.theory))]

(* The context at an offset of a source, loaded through [read], and the
   resumable proof block there; [configured] loads with the configured
   backend and publishes the load. *)
let capture ?(configured = true) (environment : Environment.t) ~read ~sources name offset =
  let prefix = ref None in
  let backend = if configured then environment.backend else None in
  let view, final = match Theory_loader.shared_load ~jobs:environment.jobs ~concurrent_reads:true ?control:(Environment.active_control ())
                     ?on_steps:(Environment.count_theory_steps ()) ~on_activity:(Domain.DLS.get Environment.activity_sink)
                     ~requester:Environment.requester ~publish:configured ~on_failure:(fun p -> prefix := Some p)
                     ?backend environment.authority ~read name with
    | Ok (_, entry) -> Queries.checked entry, Some entry
    | Error diagnostic -> (match !prefix with
        | Some prefix when Theory_name.to_string prefix.document.name = Theory_name.to_string name -> Queries.prefix prefix, None
        | _ -> raise (Diagnostic.Rejected diagnostic)) in
  let source = match read name with Ok source -> source | Error message -> refuse Source_unavailable message in
  let cursor = Queries.at_offset (Document_text.make source) offset in
  let snapshot = Queries.snapshot ?control:(Environment.active_control ()) view cursor in
  let theory = match final with
    | Some {held = Whole checked | Without_results checked; theory; _} ->
        (* After its last command, outside any proof, the capture is of the
           theory importers hold: an image's, or the one a later check kept
           because importers could observe no change ({!Theory_loader}). The
           theory its commands' results reach may be a re-elaboration, with
           fresh nominal declarations. An image keeps no lexical contexts
           between its commands at all. *)
        let stop = List.fold_left (fun stop (command : Theory_syntax.command) -> max stop command.range.stop)
            0 checked.document.commands in
        let enclosed = match snapshot with Some {context = Some _; _} -> true | Some _ | None -> false in
        if offset >= stop && not enclosed then theory
        else if List.length checked.results <> List.length checked.document.commands then
          refuse Source_context_unavailable
            ("the checked source has no retained command contexts at this position: " ^ Source.uri source)
        else Queries.context ?control:(Environment.active_control ()) view cursor
    | Some {held = Base | Released; _} | None -> Queries.context ?control:(Environment.active_control ()) view cursor in
  let context = {kind = Captured; theory; anchor = theory; imports = []; sources = List.map pin (sources ());
                 declarations = []; origin = Some (source, offset); warnings = [];
                 footprint = [Research_handles.part ~bytes:(context_bytes + reflection_bytes theory)]} in
  let branch = match snapshot with
    | Some ({continuation = Some state; _} as snapshot) ->
        (* A claim's input is observed over its statement, which precedes its proof. *)
        let stop = match snapshot.phase with After | Finalised _ -> snapshot.range.stop | Before | Failed -> max snapshot.proof.start snapshot.range.start in
        let prefix = Source.slice (Source.range source snapshot.proof.start stop) in
        let prefix = if String.trim prefix = "" then "proof -" else prefix in
        Some {(fresh context ~declaration:"" ~state) with resume = Some (snapshot.proof, prefix)}
    | _ -> None in
  context, branch

let capture_live (environment : Environment.t) ?version ~uri ~line ~character () =
  let name = Environment.theory_of_uri environment uri in
  let read, sources = Environment.captured_read environment in
  let source = match read name with Ok source -> source | Error message -> refuse Source_unavailable message in
  let current = Environment.editor_version environment source in
  Option.iter (fun requested ->
      if requested <> current then
        refuse Source_version (Printf.sprintf "the document is at version %d, not the requested %d" current requested)) version;
  let context, branch = capture environment ~read ~sources name (Source.offset source {line; character}) in
  current, context, branch

let complete_state ?control branch state commands =
  let branch = {branch with state; commands = branch.commands @ [commands]; warnings = []} in
  if Proof_check.pending state <> [] then branch
  else
    let theorem = Proof_check.finish ?control state in
    let result = Option.map (fun prepared ->
        let result = Theory_document.finalise ?control prepared theorem |> unwrap in
        let source = declaration_source branch in
        {branch.context with theory = result.theory; declarations = branch.context.declarations @ [source];
         footprint = branch.context.footprint @ [extension_part ~before:branch.context.theory ~after:result.theory source]})
        branch.prepared in
    {branch with theorem = Some theorem; result}

let execute ?control branch (commands : Research_diagnostic.input) =
  let control = match control with Some _ -> control | None -> Environment.active_control () in
  if Option.is_some branch.theorem then
    refuse Branch_proved "this branch is already proved; formulate another goal in its result context";
  let on_occurrences, warnings = Theory_document.watch ~on_warning:Environment.warn (language branch) in
  let proof = proof commands in
  let (state, _), proof_warnings = Theory_document.collect_proof_warnings ~on_warning:Environment.warn ~at:proof.range
      (fun () -> Proof_check.advance ?control ~on_occurrences branch.state proof |> unwrap) in
  {(complete_state ?control branch state (commands_of commands)) with warnings = warnings () @ proof_warnings}

type step = Commands of string | Method of string

(* A step run under the request's control, recording its trace and, when
   the request asks for one, its profile. *)
let derived ?parent ~from action =
  let profile = ref None in
  let result, trace = Environment.traced ~on_profile:(fun json -> profile := Some json) action in
  {result with parent; trace; profile = !profile; lineage = from.lineage @ result.warnings}

let experiment ~parent branch step =
  let commands : Research_diagnostic.input = match step with
    | Commands text -> Research_diagnostic.agent_text "commands" text
    | Method text -> {argument = "method"; before = "apply ("; text; after = ")"} in
  (* What an earlier statement or step warned of may defeat this proof
     search, so a call stopped by its limit says so. *)
  List.iter Environment.warn branch.lineage;
  derived ~parent ~from:branch (fun control -> execute ~control branch commands)

type composition = Show | Have of string

let compose ?mode ?parent ~proof:child destination =
  let theorem = match child.theorem with
    | Some theorem -> theorem
    | None -> refuse Branch_open "composition requires a completed proof" in
  if not (Kernel.Signature.admits (Theory.signature (language destination)) theorem) then
    refuse Branch_foreign "the helper uses declarations outside this branch's nominal signature";
  if Option.is_some destination.theorem then refuse Branch_proved "destination branch is already proved";
  List.iter Environment.warn destination.lineage;
  derived ?parent ~from:destination (fun control -> match child.local_claim with
  | Some (claim, _, _) ->
      if Option.is_some mode then Tool_failure.invalid_argument "a scoped claim retains its original command and label; omit mode and name";
      let state = Proof_check.join ~control ~parent:destination.state claim theorem |> unwrap in
      complete_state ~control destination state (declaration_source child)
  | None ->
  (* A composed helper must parse to exactly one lemma. *)
  let[@warning "-4"] lemma = match (document (Research_diagnostic.generated (child.declaration ^ "\nproof -\nqed"))).commands with
    | [{Theory_syntax.node = Lemma lemma; _}] -> lemma
    | _ -> Tool_failure.invalid_argument "compose a proved lemma; use a construction's result context for new declarations" in
  let presentation = Parser.parse_lemma_range (Theory.syntax child.context.theory)
      ~scope:(Theory.scope child.context.theory) lemma.statement |> unwrap in
  let options = { (Printer.options (Theory.syntax child.context.theory)) with fixed = presentation.fixed } in
  let fixed = List.map (fun variable ->
      let name, ty = Syntax.destruct_variable variable in "fix " ^ name ^ " : " ^ Printer.Round_trip.string_of_type options ty) presentation.fixed in
  let written = List.length (Lemma_presentation.written_assumptions presentation) in
  let assumed = List.map (fun (name, proposition) -> "assume " ^ (if name = "" then "" else name ^ ": ")
      ^ Printer.Round_trip.string_of_term options proposition)
      (List.filteri (fun index _ -> index < written) presentation.assumptions
       @ List.map (fun premise -> "", premise) presentation.coherence
       @ List.filteri (fun index _ -> index >= written) presentation.assumptions) in
  (* The helper's script may cite its assumptions together as [assms]. *)
  let assumed = match List.map fst (Lemma_presentation.written_assumptions presentation) with
    | [] -> assumed
    | [name] when name = Lemma_presentation.assumptions_bundle -> assumed
    | names -> assumed @ ["note " ^ Lemma_presentation.assumptions_bundle ^ " = " ^ String.concat " " names] in
  let conclusion = Printer.Round_trip.string_of_term (Printer.options (Theory.syntax (language destination))) (Kernel.conclusion theorem) in
  let command = match Option.value ~default:Show mode with
    | Show -> "show " ^ conclusion
    | Have name -> "have " ^ name ^ ": " ^ conclusion in
  let commands = command ^ "\nproof -\n" ^ String.concat "\n" (fixed @ assumed @ child.commands) ^ "\nqed" in
  execute ~control destination (Research_diagnostic.generated commands))

let compare ~left:(left_id, left) ~right:(right_id, right) =
  let target branch = Option.map Theory_document.obligation branch.prepared in
  let same_target = match target left, target right with
    | Some a, Some b -> Kernel.alpha_equal a.w b.w && World.leq a.bound b.bound && World.leq b.bound a.bound
        && List.length a.ctx = List.length b.ctx && List.for_all2 Kernel.alpha_equal a.ctx b.ctx
        && List.length a.asl = List.length b.asl
        && List.for_all2 (fun (name, th) (other, proof) -> name = other && th == proof) a.asl b.asl
    | _ -> false in
  obj ["sameTargetAndAllowance", J.Bool same_target;
       "left", receipt left_id left; "right", receipt right_id right;
       "leftGradeWithinRight", (match left.theorem, right.theorem with
           | Some a, Some b -> J.Bool (World.leq (Kernel.grade a) (Kernel.grade b)) | _ -> J.Null);
       "gradeEvidence", str "actual checked theorem dependencies; no minimality claim"]

(* A standalone declaration's private names move into its destination
   theory; checking it there remains a separate operation. *)
let relocate branch destination text =
  let original = Theory_name.to_string (Theory.name branch.context.theory) in
  if destination = original then text, [] else (
  if Option.is_some branch.context.origin || Option.is_some branch.local_claim || Option.is_some branch.resume then
    Tool_failure.invalid_argument "destination theory relocation requires a standalone declaration, not a captured source or local claim";
  Research_relocation.relocate ~anchor:branch.context.anchor ~final:(outcome branch).theory ~destination text)

type format = Source | Document

let materialize ?theory format branch =
  if Option.is_none branch.theorem then refuse Branch_open "finish every obligation before materializing a declaration";
  let original = Theory_name.to_string (Theory.name branch.context.theory) in
  let destination = Option.value ~default:original theory |> Theory_name.of_string |> Theory_name.namespace |> Theory_name.to_string in
  checked_source_size (branch.context.declarations @ branch.commands @ [branch.declaration]);
  let text = match branch.local_claim, branch.resume with
    | Some _, _ -> declaration_source branch
    | None, None -> String.concat "\n\n" (branch.context.declarations @ [declaration_source branch])
    | None, Some _ -> proof_source branch in
  let text, relocations = relocate branch destination text in
  let payload = match format with
    | Source -> "source", str text
    | Document -> "document", (match theory, branch.context.origin, branch.local_claim, branch.resume with
        | Some _, None, None, None ->
            let imports = String.concat "" (List.map (fun name -> "open import " ^ name ^ "\n") branch.context.imports) in
            str ("theory " ^ destination ^ " where\n\n" ^ imports ^ text ^ "\n")
        | _ -> Tool_failure.invalid_argument "document format requires a destination theory and a standalone declaration") in
  obj ["scope", str (branch_scope branch); payload;
       "sourceTheory", str original; "targetTheory", str destination;
       "relocations", J.Array (List.map (fun (before, after) -> obj ["from", str before; "to", str after]) relocations);
       "replace", (match branch.resume with None -> J.Null | Some (range, _) -> obj [
           "uri", str (Source.uri range.source); "version", J.integer (Source.version range.source); "range", Lsp_json.range range]);
       "imports", strings branch.context.imports; "semanticProofChecked", J.Bool true; "destinationChecked", J.Bool false]

(* A checkpoint names the sources it was made against by their digests,
   never their text: it is restored against the workspace only while those
   sources are unchanged. *)
let checkpoint_format = "graded-research-2"

let rec checkpoint_at ~depth branch =
  if depth > claim_limit then Graded.Refusal.refuse "checkpoint claim nesting exceeds 128";
  obj ["parentCheckpoint", Option.fold ~none:J.Null ~some:(fun (_, _, parent) -> checkpoint_at ~depth:(depth + 1) parent) branch.local_claim;
    "format", str checkpoint_format;
    "origin", Option.fold ~none:J.Null ~some:(fun (source, offset) -> obj ["uri", str (Source.uri source); "offset", J.integer offset]) branch.context.origin;
    "resumed", J.Bool (Option.is_some branch.resume);
    "kind", str (match branch.context.kind with
        | Foundation -> "foundation" | Pinned _ -> "pinned" | Combined -> "combined" | Captured -> "captured");
    "theory", (match branch.context.kind with Pinned name -> str name | Foundation | Combined | Captured -> J.Null);
    "imports", strings branch.context.imports;
    "sources", J.Array (List.map (fun (pin : pin) -> obj ["name", str (Theory_name.to_string pin.name);
        "uri", str pin.uri; "digest", str pin.digest]) branch.context.sources);
    "declarations", strings branch.context.declarations;
    "declaration", str branch.declaration; "commands", strings branch.commands]

let checkpoint branch = checkpoint_at ~depth:0 branch

(* The sources a checkpoint was saved against, as the workspace now holds
   them, provided each is unchanged; otherwise the restore is refused. *)
let pinned_sources environment pinned =
  let read, _ = Environment.captured_read environment in
  List.map (fun (name, uri, digest) ->
      let refuse reason = refuse Checkpoint_source_changed (Printf.sprintf
          "the checkpoint was saved against %s (%s), which %s; a checkpoint is restored only against the sources \
           it was saved against, so restore it before changing them, or open a new context"
          (Theory_name.to_string name) (Workspace.display uri) reason) in
      match read name with
      | Ok source when Workspace.digest (Source.text source) = digest -> name, source
      | Ok _ -> refuse "has changed since"
      | Error _ -> refuse "can no longer be read") pinned

let rec restore_at ~depth (environment : Environment.t) recipe =
  let string key json = J.field key J.as_string json in
  if depth > claim_limit then Tool_failure.invalid_argument "checkpoint claim nesting exceeds 128";
  if string "format" recipe <> checkpoint_format then
    refuse Checkpoint_format ("unsupported checkpoint format; this server restores " ^ checkpoint_format);
  (* Only an object is a parent checkpoint. *)
  let[@warning "-4"] initial = match J.member_opt "parentCheckpoint" recipe with
    | Some (J.Object _ as parent) ->
        formulate_local ~argument:"checkpoint" (restore_at ~depth:(depth + 1) environment parent) (string "declaration" recipe)
    | _ ->
  let sources = pinned_sources environment (J.field "sources" (J.elements (fun item ->
      Theory_name.namespace (Theory_name.of_string (string "name" item)), string "uri" item, string "digest" item)) recipe) in
  let imports = J.field "imports" (J.elements J.as_string) recipe in
  let read name = match List.find_opt (fun (pinned, _) -> Theory_name.to_string pinned = Theory_name.to_string name) sources with
    | Some (_, source) -> Ok source
    | None -> Error (Theory_name.to_string name ^ " is not among the sources the checkpoint was saved against") in
  let reading = Environment.capturing read in
  let load = Environment.load_through environment reading in
  let origin = match J.member_opt "origin" recipe with Some (J.Object _ as origin) -> Some origin | _ -> None in
  (* A recipe saved before kinds were recorded says how its context was
     opened only by its imports: one is the theory it pinned, several the
     imports it combined, and none the foundation. *)
  let kind = match J.member_opt "kind" recipe, imports with
    | Some (J.String "foundation"), _ -> Foundation
    | Some (J.String "pinned"), _ -> Pinned (string "theory" recipe)
    | Some (J.String "combined"), _ -> Combined
    | Some (J.String "captured"), _ -> Captured
    | Some (J.String other), _ -> refuse Checkpoint_format ("unknown checkpoint context kind " ^ other)
    | _, _ when Option.is_some origin -> Captured
    | _, [] -> Foundation
    | _, [name] -> Pinned name
    | _, _ -> Combined in
  let context, captured = match kind, origin with
    | Captured, Some origin ->
        let name = Environment.theory_of_uri environment (string "uri" origin) in
        capture ~configured:false environment ~read ~sources:(fun () -> sources) name (J.field "offset" J.as_integer origin)
    | Captured, None -> refuse Checkpoint_format "a checkpoint of a captured context must give its origin"
    | (Foundation | Pinned _ | Combined), _ ->
        let theory, _, footprint = opened environment reading kind imports in
        {kind; theory; anchor = theory; imports; sources = List.map pin sources; declarations = []; origin = None;
         warnings = []; footprint}, None in
  let context = List.fold_left (fun context text ->
      extend_with ~argument:"checkpoint" ~reading ~load context text) context
      (J.field "declarations" (J.elements J.as_string) recipe) in
  if J.member_opt "resumed" recipe = Some (J.Bool true) then
    match captured with
    | Some branch -> branch
    | None -> refuse Checkpoint_unresumable "checkpoint no longer identifies a resumable command boundary"
  else formulate ~argument:"checkpoint" context (string "declaration" recipe) in
  List.fold_left (fun branch text -> execute branch (Research_diagnostic.agent_text "checkpoint" text)) initial
    (J.field "commands" (J.elements J.as_string) recipe)

let restore environment recipe = restore_at ~depth:0 environment recipe
