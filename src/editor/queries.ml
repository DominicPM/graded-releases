[@@@warning "+4"]

(** Query results carry text and locations only. Context selection respects
    command order rather than exposing the final theory throughout the file. *)
open Graded

module Fact_names = Stdlib.Map.Make (String)

(* What a completion candidate names. It decides the item's LSP
   CompletionItemKind and which declaration its documentation resolves to. *)
type candidate = Pattern_name | Local_name | Method_name | Macro_name | Transformation_name | Fact_name | Constant_name | Type_name | Bundle_name

type t = {
  initial : Theory.t;
  theory : Theory.t;
  commands : Theory_syntax.command list;
  results : Theory_document.result list;
  failed_proof : Theory_document.observations;
  failed_occurrences : Parser.occurrence list;
  checked_source : Source.t option;
  (** The snapshot the commands were checked against; absent without commands. *)
  imports : Theory_syntax.import list;
  warnings : Diagnostic.t list;
  mutable completion_index : completion_index option;
  (** The most recent {!completion_index}, shared by a burst of completions
      within a command: the cursor's proof state changes, its theory does not. *)
}

and completion_index = {
  of_theory : Theory.t;
  declarations : (string * candidate) list;
  known : (string, unit) Hashtbl.t;
}

type cursor = { text : Document_text.t; source : Source.t; offset : int }

let cursor text position =
  let source = Document_text.source text in
  {text; source; offset = Source.offset source position}

let at_offset text offset =
  let source = Document_text.source text in
  ignore (Source.range source offset offset);
  {text; source; offset}

(* What the check measured as slow, as the hints that say what to do. They
   are information and warnings of a check's cost, never of its text. *)
let slow_checking source (report : Slow_proof.report) =
  if report.declarations = [] && Option.is_none report.theory then [] else Slow_proof.diagnostics source report

let document (checked : Theory_document.checked) =
  {initial = checked.initial; theory = checked.theory;
   commands = checked.document.commands; results = checked.results; failed_proof = Theory_document.no_observations;
   failed_occurrences = []; checked_source = Some checked.document.source;
   imports = checked.document.imports; completion_index = None;
   warnings = checked.warnings @ List.concat_map (fun (result : Theory_document.result) -> result.warnings) checked.results
              @ slow_checking checked.document.source (Slow_proof.of_checked checked)}

let checked (entry : Theory_loader.entry) = match entry.checked with
  | None -> {initial = entry.theory; theory = entry.theory; commands = []; results = []; failed_proof = Theory_document.no_observations;
             failed_occurrences = []; checked_source = None; imports = []; completion_index = None; warnings = []}
  | Some checked -> document checked

let prefix (prefix : Theory_document.prefix) =
  {initial = prefix.initial; theory = prefix.theory;
   commands = prefix.document.commands; results = prefix.results; failed_proof = prefix.failed_proof;
   failed_occurrences = prefix.failed_occurrences; checked_source = Some prefix.document.source;
   imports = prefix.document.imports; completion_index = None;
   warnings = List.concat_map (fun (result : Theory_document.result) -> result.warnings) prefix.results
              @ slow_checking prefix.document.source (Slow_proof.of_prefix prefix)}

let warnings view = view.warnings

(* A view may answer for a newer text of its document. Text before the first
   changed byte and after the last one is unchanged, so its offsets carry
   over; an offset inside the changed region maps to where the change begins,
   whose context is the nearest one the view has checked. *)
type alignment = Same | Shifted of { prefix : int; old_suffix : int; delta : int }

let align view (source : Source.t) = match view.checked_source with
  | None -> Same
  | Some checked when checked == source -> Same
  | Some checked ->
      let old_text = Source.text checked and text = Source.text source in
      let limit = min (String.length old_text) (String.length text) in
      let prefix = ref 0 in
      while !prefix < limit && old_text.[!prefix] = text.[!prefix] do incr prefix done;
      let continuation text index = index < String.length text && Char.code text.[index] land 0xC0 = 0x80 in
      while !prefix > 0 && (continuation old_text !prefix || continuation text !prefix) do decr prefix done;
      let suffix = ref 0 in
      while !suffix < limit - !prefix
            && old_text.[String.length old_text - 1 - !suffix] = text.[String.length text - 1 - !suffix] do incr suffix done;
      let delta = String.length old_text - String.length text in
      Shifted {prefix = !prefix; old_suffix = String.length old_text - !suffix; delta}

(* The offset in the view's checked source; [exact] when it is unchanged text. *)
let locate alignment offset = match alignment with
  | Same -> offset, true
  | Shifted {prefix; old_suffix; delta} ->
      if offset <= prefix then offset, true
      else if offset + delta >= old_suffix then offset + delta, true
      else prefix, false

let view_offset view (cursor : cursor) = fst (locate (align view cursor.source) cursor.offset)

let view_range view (range : Source.range) = match view.checked_source with
  | None -> None
  | Some checked ->
      let alignment = align view range.source in
      match locate alignment range.start, locate alignment range.stop with
      | (start, true), (stop, true) when start <= stop -> Some (Source.range checked start stop)
      | _ -> None

(* A location the view recorded in its checked source, as a location in the
   cursor's newer text: unchanged text maps across, and a location in the
   changed region no longer exists. Other sources' locations are unaffected. *)
let current_location_in view (source : Source.t) =
  (* The edit is found once, however many locations are mapped across it. *)
  let alignment = lazy (align view source) in
  fun (range : Source.range) ->
    (* Only a range of the checked text can need shifting across the edit. *)
    match view.checked_source, Lazy.force alignment with
    | Some checked, Shifted {prefix; old_suffix; delta}
      when Source.uri range.source = Source.uri checked && Source.version range.source = Source.version checked ->
        (* At an insertion point, a start belongs to the text after it and an
           end to the text before it. *)
        let map_start offset = if offset >= old_suffix then Some (offset - delta) else if offset <= prefix then Some offset else None in
        let map_stop offset = if offset <= prefix then Some offset else if offset >= old_suffix then Some (offset - delta) else None in
        (* Mappable endpoints are not enough when the range spans the edit. *)
        if range.start < old_suffix && range.stop > prefix then None
        else (match map_start range.start, map_stop range.stop with
         | Some start, Some stop when start <= stop -> Some (Source.range source start stop)
         | _ -> None)
    | (Some _ | None), (Same | Shifted _) -> Some range

let current_location view (cursor : cursor) = current_location_in view cursor.source

let current_locations view cursor ranges = List.filter_map (current_location view cursor) ranges

let theory_before view offset =
  let rec before theory commands results = match commands, results with
    | command :: commands, (result : Theory_document.result) :: results
        when command.Theory_syntax.range.stop <= offset -> before result.theory commands results
    | _ -> theory in
  before view.initial view.commands view.results

let contains (range : Source.range) offset = range.start <= offset && offset <= range.stop

(* The observations of every proof enclosing the cursor, and of the proof a
   claim opens when the cursor is on its statement. *)
let observations ?control view offset =
  let rec find commands results = match commands, results with
    | command :: commands, (result : Theory_document.result) :: results ->
        if contains command.Theory_syntax.range offset then Theory_document.snapshots ?control result.proof
        else find commands results
    | _ -> Theory_document.snapshots ?control view.failed_proof in
  let snapshots = find view.commands view.results in
  let proofs = List.sort_uniq compare (List.filter_map (fun (snapshot : Proof_check.snapshot) ->
      if contains snapshot.proof offset || contains snapshot.range offset
      then Some (snapshot.proof.start, snapshot.proof.stop) else None) snapshots) in
  List.filter (fun (snapshot : Proof_check.snapshot) -> List.mem (snapshot.proof.start, snapshot.proof.stop) proofs) snapshots

let select snapshots offset =
  (* The innermost observed range containing the cursor is its lexical
     context: a block, a nested claim or the tactic under the cursor. Within
     that context the latest observation completed before the cursor wins, so
     the end of a step shows the state after it rather than the state entering
     the enclosing block. With nothing completed yet, the context's input
     state applies. Outside every range, the whole proof is the context. *)
  let indexed = List.mapi (fun index snapshot -> index, snapshot) snapshots in
  let width (snapshot : Proof_check.snapshot) = snapshot.range.stop - snapshot.range.start in
  let innermost = List.fold_left (fun best ((_, (snapshot : Proof_check.snapshot)) as item) ->
      if not (snapshot.range.start <= offset && offset < snapshot.range.stop) then best
      else match best with
        | Some (_, previous) when width previous <= width snapshot -> best
        | _ -> Some item) None indexed in
  let context_start = match innermost with Some (_, snapshot) -> snapshot.range.start | None -> min_int in
  let completed = List.filter (fun (_, (snapshot : Proof_check.snapshot)) ->
      context_start <= snapshot.range.start && snapshot.range.stop <= offset) indexed in
  match List.rev completed, innermost with
  | latest :: _, _ -> Some latest
  | [], Some context -> Some context
  | [], None ->
      List.fold_left (fun best ((_, (snapshot : Proof_check.snapshot)) as item) -> match best with
          | Some (_, (previous : Proof_check.snapshot)) when previous.range.start <= snapshot.range.start -> best
          | _ -> Some item) None indexed

let snapshot_at ?control view offset = Option.map snd (select (observations ?control view offset) offset)

let context_at ?control view offset = match snapshot_at ?control view offset with
  | Some {context = Some context; _} -> context.language
  | _ -> theory_before view offset

let snapshot ?control view cursor = snapshot_at ?control view (view_offset view cursor)

let context ?control view cursor = context_at ?control view (view_offset view cursor)

let selected_snapshot ?control ?observation view cursor = match observation with
  | None -> snapshot ?control view cursor
  | Some index ->
      let snapshots = observations ?control view (view_offset view cursor) in
      if index < 0 || index >= List.length snapshots then invalid_arg "proof observation has expired";
      Some (List.nth snapshots index)

let local_context = function
  | Some {Proof_check.goals = goal :: _; _} ->
      let facts = List.fold_left (fun facts (name, theorem) ->
          if name = "" then facts else
          Fact_names.update name (fun previous -> Some (theorem :: Option.value ~default:[] previous)) facts)
          Fact_names.empty goal.Tactics.asl in
      goal.ctx, (Fact_names.bindings facts |> List.map (fun (name, ths) -> name, List.rev ths))
  | Some {context = Some context; _} -> context.variables,
      List.filter (fun (name, ths) -> name <> "" && ths <> []) (("this", context.current) :: context.facts)
  | _ -> [], []

let tokens range =
  let prefix = ref [||] in
  try Lexer.scan_theory ~on_failure:(fun tokens -> prefix := tokens) range
  with Lexer.Error _ -> !prefix

let render ?(fixed = []) theory =
  let options = Printer.options (Theory.syntax theory) in
  Printer.string_of_term_in {options with fixed} (Theory.scope theory)

let is_variable : Parser.occurrence_kind -> bool = function
  | Variable _ -> true
  | Type_variable _ | Type_constructor _ | Type_alias _ | Constant _ | Notation _ | Fact _ | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _ -> false

(* The notation an occurrence names, and the alias it applies with its
   arguments. *)
let notation_named : Parser.occurrence_kind -> string option = function
  | Notation name -> Some name
  | Variable _ | Type_variable _ | Type_constructor _ | Type_alias _ | Constant _ | Fact _ | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _ -> None

let applied_alias : Parser.occurrence_kind -> _ option = function
  | Type_alias (name, Some arguments) -> Some (name, arguments)
  | Type_alias (_, None) | Variable _ | Type_variable _ | Type_constructor _ | Constant _ | Notation _ | Fact _
  | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _ -> None

(* Whether [token] is one an occurrence can be shown on: an identifier for any
   occurrence, a symbol or numeral for a notation. Punctuation shows nothing. *)
let shows_occurrence (occurrence : Parser.occurrence) (token : Lexer.token) =
  (match[@warning "-4"] token.kind with
   | Name _ | Type_variable _ -> (match occurrence.kind with Parentheses _ -> false | _ -> true)
   | Symbol _ | Numeral _ -> Option.is_some (notation_named occurrence.kind)
   | _ -> false)

(* The semantic token type an occurrence is shown with, as [classify] gives it
   for source text, and the declaration it names. *)
let occurrence_token theory (kind : Parser.occurrence_kind) = match kind with
  | Variable _ -> "variable", None
  | Type_variable _ -> "type", None
  | Type_constructor name | Type_alias (name, _) -> "type", Some ("type", name)
  | Constant name ->
      (if Datatype_registry.is_constructor (Theory.syntax theory).datatypes name then "enumMember" else "function"),
      Some ("constant", name)
  | Notation name -> (if Pattern_alias.mem name (Theory.syntax theory).patterns then "enumMember" else "operator"), Some ("notation", name)
  | Fact name when Theory.is_rule_set_name theory (Ident.of_string name) ->
      "fact", Some ("ruleset", name)
  | Fact name -> "fact", Some ("fact", name)
  | Application (constant, _) -> "function", Some ("constant", constant)
  | Lambda _ -> "function", None
  | Notated _ | Qualified _ -> "operator", None
  | Parentheses _ -> "operator", None

(* A display with its occurrences, each narrowed to the token that shows it
   and ranged in UTF-16 code units. A variable carries its type when every
   variable of its name in [types] has the same one. *)
let annotated theory ?(types = []) (text, occurrences) =
  let shown = List.filter_map (fun (occurrence : Parser.occurrence) ->
      Array.find_opt (shows_occurrence occurrence) (tokens occurrence.range)
      |> Option.map (fun (token : Lexer.token) -> token.range, occurrence.kind)) occurrences
    |> List.stable_sort (fun ((a : Source.range), _) ((b : Source.range), _) -> compare a.start b.start) in
  (* Two occurrences may be shown by one token; the first is kept. *)
  let rec disjoint stop = function
    | ((range : Source.range), _) :: rest when range.start < stop -> disjoint stop rest
    | ((range : Source.range), _ as span) :: rest -> span :: disjoint range.stop rest
    | [] -> [] in
  (* The spans are disjoint and ordered, so each offset is converted from
     the one before it, keeping the conversion linear in the text. *)
  let byte = ref 0 and units = ref 0 in
  let utf16_offset stop =
    units := !units + Text.utf16_length ~start:!byte ~stop text;
    byte := stop;
    !units in
  let spans = List.map (fun ((range : Source.range), kind) ->
      let token_type, entity = occurrence_token theory kind in
      let spelling = Source.slice range in
      let typed = if is_variable kind then (match List.sort_uniq compare (List.filter_map (fun (name, ty) ->
          if name = spelling then Some ty else None) types) with [ty] -> Some ty | _ -> None) else None in
      let start = utf16_offset range.start in
      let stop = utf16_offset range.stop in
      let expansion = Option.bind (applied_alias kind) (fun (name, arguments) ->
          Option.map fst (Entity_signature.alias_expansion theory name arguments)) in
      {Query_result.start; stop; token = token_type; entity; expansion; variable_type = typed}) (disjoint 0 shown) in
  Query_result.Spanned {text; spans}

(* Every variable a term binds or leaves free, by name. *)
let variables tm =
  let rec collect found = function
    | Kernel.Variable _ as v -> v :: found
    | Kernel.Application (f, x, _) -> collect (collect found f) x
    | Kernel.Abstraction (v, body, _) -> collect (Kernel.var_term v :: found) body
    | Kernel.Constant _ -> found in
  collect [] tm

type display = Plain | Annotated

(* Webviews know their actual width; give them unbroken source and let CSS
   wrap at that width instead of baking the formatter's terminal margin in. *)
let editor_options theory = {(Printer.options (Theory.syntax theory)) with margin = 1_000_000}

(* A term as the editor shows it: plain text for a client that only reads it,
   or text with its occurrences for one that highlights and links them. *)
let displayed_term display ?(fixed = []) theory tm = match display with
  | Plain -> Query_result.Plain_text (render ~fixed theory tm)
  | Annotated ->
      let options = editor_options theory in
      let type_text ty = Printer.string_of_type_in options (Theory.scope theory) ty in
      let types = List.map (fun v -> let name, ty = Syntax.destruct_variable v in name, type_text ty) (fixed @ variables tm) in
      annotated theory ~types (Printer.annotated_term_in {options with fixed} (Theory.scope theory) tm)

let displayed_type display theory ty =
  let options = match display with Plain -> Printer.options (Theory.syntax theory) | Annotated -> editor_options theory in
  match display with
  | Plain -> Query_result.Plain_text (Printer.string_of_type_in options (Theory.scope theory) ty)
  | Annotated -> annotated theory (Printer.annotated_type_in options (Theory.scope theory) ty)

let displayed_variables display theory = List.map (fun v ->
    let name, ty = Syntax.destruct_variable v in {Query_result.name; ty = displayed_type display theory ty})

(* A goal's assumptions and a context's facts leave out the open locale's
   lemmas, as a refusal's goals do: every goal in the locale holds them, there
   may be hundreds, and printing each one would dominate the view. Their
   number is given instead. *)
let rendered_goals display theory goals =
  let held = Proof_report.locale_fact theory in
  List.map (fun (goal : Tactics.goal) ->
      let term = displayed_term display ~fixed:goal.ctx theory in
      let locale, own = List.partition (fun (_, theorem) -> held theorem) (Proof_report.assumptions goal) in
      {Query_result.variables = displayed_variables display theory goal.ctx;
       assumptions = List.map (fun (name, theorem) ->
           {Query_result.name; proposition = term (Kernel.conclusion theorem); grade = Kernel.grade theorem}) own;
       locale_facts = List.length locale;
       conclusion = term goal.w;
       bound = goal.bound}) goals

let rendered_context display theory (context : Proof_check.context_snapshot) =
  let held = Proof_report.locale_fact theory in
  let facts = List.map (fun (name, ths) -> name, List.filter (fun th -> not (held th)) ths) context.facts in
  let locale = List.fold_left (fun count (_, ths) -> count + List.length (List.filter held ths)) 0 context.facts in
  let term = displayed_term display ~fixed:context.variables theory in
  let theorem th = {Query_result.proposition = term (Kernel.conclusion th); grade = Kernel.grade th;
                    hypotheses = List.map term (Kernel.hypotheses th)} in
  let theorems = List.map theorem in
  let calculation_kind = match Proof_calculation.kind context.calculation with `Empty -> "empty" | `Relation -> "relation" | `Collection -> "collection" in
  {Query_result.goal_free = context.goal_free;
   variables = displayed_variables display theory context.variables;
   local_parameters = displayed_variables display theory context.local_parameters;
   facts = List.map (fun (name, ths) -> name, theorems ths)
       (List.filter (fun (_, ths) -> ths <> []) (Proof_report.label_unnamed facts));
   locale_facts = locale;
   current = theorems context.current; chained = theorems context.chained;
   calculation_kind; calculation = theorems (Proof_calculation.facts context.calculation);
   cases = context.cases;
   deferred_goals = context.deferred_goals;
   abbreviations = List.map (fun (name, value) -> name, term value) context.abbreviations;
   enclosing_claim = Option.map term context.enclosing_claim}

let phase = function Proof_check.Before -> "before" | After -> "after" | Failed -> "failed" | Finalised _ -> "finalised"

let goals ?control ?observation entry cursor =
  let offset = view_offset entry cursor in
  let theory = context_at ?control entry offset in
  let snapshots = observations ?control entry offset in
  let selected = match observation with
    | None -> select snapshots offset
    | Some index ->
        if index < 0 || index >= List.length snapshots then invalid_arg "proof observation has expired";
        Some (index, List.nth snapshots index) in
  match selected with
  | None -> Query_result.Unobserved
  | Some (index, snapshot) ->
      let theory = match snapshot.context with None -> theory | Some context -> context.language in
      let observations = List.mapi (fun id (s : Proof_check.snapshot) ->
          {Query_result.id; range = s.range; phase = phase s.phase; focused = s.focused;
           goal_count = List.length s.goals}) snapshots in
      Query_result.Observed {
        range = snapshot.range; proof_range = snapshot.proof; index; phase = phase snapshot.phase;
        focused = snapshot.focused; observations;
        trace_truncated = List.exists (fun (s : Proof_check.snapshot) -> s.omitted > 0) snapshots;
        goals = rendered_goals Annotated theory snapshot.goals;
        context = Option.map (rendered_context Annotated theory) snapshot.context;
        theorem_grade = (match snapshot.phase with Finalised grade -> Some grade | Before | After | Failed -> None)}

(* The dotted name at the cursor, such as [step.IH] or [origin.hyps], whose
   components the lexer may deliver as separate tokens. Components must touch
   their dots. A trailing dot is kept, so that completion after [step.] sees
   the qualifier it is extending. *)
let word text offset =
  let source = Document_text.source text in
  let all = Document_text.tokens text in
  let count = Array.length all in
  let is_name index = index >= 0 && index < count && (match[@warning "-4"] all.(index).Lexer.kind with Name _ -> true | _ -> false) in
  let is_dot index = index >= 0 && index < count && Lexer.spelling all.(index) = "." in
  let touching left right = all.(left).Lexer.range.stop = all.(right).Lexer.range.start in
  let rec first index = if is_dot (index - 1) && is_name (index - 2) && touching (index - 2) (index - 1)
      && touching (index - 1) index then first (index - 2) else index in
  let rec last index =
    if is_dot (index + 1) && touching index (index + 1) then
      if is_name (index + 2) && touching (index + 1) (index + 2) then last (index + 2) else index + 1
    else index in
  let under = Seq.find (fun index ->
      is_name index && all.(index).range.start <= offset && offset <= all.(index).range.stop) (Seq.init count Fun.id) in
  let under = match under with
    | Some _ -> under
    | None -> Seq.find (fun index -> is_dot index && all.(index).range.stop = offset && is_name (index - 1)
                                     && touching (index - 1) index) (Seq.init count Fun.id)
              |> Option.map (fun index -> index - 1) in
  Option.map (fun index ->
      let range = Source.range source all.(first index).range.start all.(last index).range.stop in
      Source.slice range, range) under

let identifier text offset = Option.bind (word text offset) (fun (text, range) ->
    try Some (Ident.of_string text, range) with Refusal.Refused _ -> None)

let bundle_reference text offset =
  (* Only a sequence of bundle names can follow [include]. Tokenisation keeps
     comments, strings and earlier commands from being mistaken for that scope. *)
  let previous = Document_text.tokens text |> Array.to_list
    |> List.filter (fun token -> token.Lexer.range.stop <= offset) |> Array.of_list in
  let rec scan index =
    if index < 0 then false else
    (* Anything but a name ends the scan. *)
    match[@warning "-4"] previous.(index).Lexer.kind with
    | Name "include" -> true
    | Name name when not (List.mem name Keywords.reserved) -> scan (index - 1)
    | _ -> false in
  scan (Array.length previous - 1)

let occurrences entry = List.concat_map (fun result -> result.Theory_document.occurrences) entry.results @ entry.failed_occurrences

let checked_source view = view.checked_source

let failed_variables view =
  view.failed_occurrences |> List.filter_map (fun (o : Parser.occurrence) ->
      if is_variable o.kind then Some o.range else None)
  |> List.sort_uniq (fun (a : Source.range) b -> compare (a.start, a.stop) (b.start, b.stop))

let occurrence entry range =
  match view_range entry range with
  | None -> None
  | Some range ->
  occurrences entry |> List.filter (fun (o : Parser.occurrence) ->
      Option.is_none (notation_named o.kind) &&
      o.range.source == range.Source.source && o.range.start <= range.start && range.stop <= o.range.stop)
  |> List.sort (fun (a : Parser.occurrence) b -> compare (a.range.stop - a.range.start) (b.range.stop - b.range.start))
  |> function [] -> None | first :: _ -> Some first.kind

(* The declaration a kind of occurrence names, where that has a name a
   source could write: the logic's own symbolic constants have none. *)
let named_by theory kind : Documentation.entity option =
  Option.bind (snd (occurrence_token theory kind)) (fun (kind, name) ->
      match Documentation.kind_of_name kind, Ident.of_string_opt name with
      | Some kind, Some name -> Some {Documentation.kind; name}
      | _ -> None)

let uses view = List.filter_map (fun (occurrence : Parser.occurrence) ->
    Option.map (fun entity -> entity, occurrence.range) (named_by view.theory occurrence.kind)) (occurrences view)

let variable_occurrences view = List.filter_map (fun (occurrence : Parser.occurrence) ->
    if is_variable occurrence.kind then Some occurrence.range else None) (occurrences view)

let commands view =
  let rec pair commands results = match commands, results with
    | command :: commands, (result : Theory_document.result) :: results -> (command, result) :: pair commands results
    | _ -> [] in
  pair view.commands view.results

(* A fact whose values cannot be derived, as an imported fact carried from
   a theory whose own check failed may be, is refused when it is asked
   for; a query shows nothing of it, and the theory's check reports why. *)
let fact theory name = try Some (Theory.fact theory name) with Refusal.Refused _ -> None

let find_fact theory name = try Theory.find_fact theory name with Refusal.Refused _ -> None

(* A cited name is a fact's or a rule set's, which reads as the fact of its
   members but is documented as the set. *)
let fact_entity theory (fact : Theory.fact) =
  {Documentation.kind = (if Theory.is_rule_set_name theory fact.name then Rule_set else Fact); name = fact.name}

let bundle_info theory name = try Theory.find_bundle theory name with Refusal.Refused _ -> None

let describe_bundle theory (info : Theory.bundle_info) =
  let scope = match info.bundle_scope with
    | Global_bundle -> "Theory scope"
    | Proof_bundle -> "Proof-local scope"
    | Locale_bundle owner -> "Requires locale context " ^ Ident.to_string owner in
  let registrations = List.concat_map (fun (attributes, theorems) ->
      let attributes = "[" ^ String.concat ", " (List.map Attribute.to_string attributes) ^ "] " in
      List.map (fun theorem ->
          let hypotheses = match Kernel.hypotheses theorem with [] -> "" | hypotheses ->
              String.concat ", " (List.map (render theory) hypotheses) ^ " ⊢ " in
          attributes ^ hypotheses ^ render theory (Kernel.conclusion theorem)
          ^ "  [" ^ World_name.name (Kernel.grade theorem) ^ "]") theorems) info.registrations in
  let notations = List.map (fun name -> "Notation: " ^ Ident.to_string name) info.notations in
  String.concat "\n" (("Bundle " ^ Ident.to_string info.bundle_name) :: scope :: registrations @ notations
    @ ["Use include to activate these declarations."])

let constructor_origins theory name =
  let syntax = Theory.syntax theory in
  let exists = Datatype_registry.is_constructor syntax.datatypes in
  match (try Namespace.resolve (Theory.scope theory) ~exists name with Refusal.Refused _ -> None) with
  | None -> []
  | Some canonical ->
      let datatype = Datatype_registry.datatype_of_constructor syntax.datatypes canonical in
      let owner, _ = Syntax.destruct_type datatype.ty in
      let fact = find_fact theory (Ident.of_string (owner ^ ".cases")) in
      Option.fold ~none:[] ~some:(fun fact -> List.filter_map (fun origin ->
          let candidates = tokens origin in
          let previous = ref "" and depth = ref 0 and found = ref None in
          Array.iter (fun token ->
              let word = Lexer.spelling token in
              if !depth = 0 && List.mem !previous ["="; "|"]
                 && (word = Ident.basename canonical || word = Ident.to_string canonical) then found := Some token.Lexer.range;
              (match Keywords.bracket [] word with
               | Opens _ -> incr depth
               | Closes -> decr depth
               | Plain -> ());
              previous := word) candidates;
          !found) fact.Theory.origins) fact

let locations theory name =
  let aliases = (Theory.syntax theory).type_aliases in
  match Namespace.resolve (Theory.scope theory) ~exists:(fun key -> Type_alias.mem key aliases) name with
  | Some canonical -> [(Option.get (Type_alias.find (Ident.to_string canonical) aliases)).range]
  | None -> match constructor_origins theory name with
  | _ :: _ as origins -> origins
  | [] ->
      match fact theory name with
      | Some fact -> fact.origins
      | None -> Theory.declaration_origins theory name

(** The notation whose literal the cursor is on, as the checked source
    recorded it, and the literal's range in the current text. *)
let notation_at entry ({text; offset; _} : cursor) =
  Document_text.tokens text
  |> Array.find_opt (fun (token : Lexer.token) -> token.range.start <= offset && offset < token.range.stop)
  |> Fun.flip Option.bind (fun (token : Lexer.token) ->
      Option.bind (view_range entry token.range) (fun (range : Source.range) ->
          List.find_map (fun (o : Parser.occurrence) -> match notation_named o.kind with
              | Some name when o.range.source == range.source && o.range.start = range.start
                                   && o.range.stop = range.stop -> Some (name, token.range)
              | _ -> None) (occurrences entry)))

let word_at = identifier

let named entry ({text; offset; _} as cursor : cursor) =
  let named kind = named_by entry.theory kind in
  match Option.bind (identifier text offset) (fun (_, range) -> occurrence entry range), notation_at entry cursor with
  | Some kind, _ -> named kind
  | None, Some (name, _) -> named (Notation name)
  | None, None -> None

let declaration_of theory name = Notation.find (Theory.syntax theory).notation name

(* A notation literal leads to the declaration it denotes, as a name does,
   and to the notation's own declaration where that denotes nothing written. *)
let rec definition ?control entry cursor =
  (* Only an empty answer with a notation under the cursor looks further. *)
  match underlying ?control entry cursor, notation_at entry cursor with
  | [], Some (name, _) ->
      let theory = context ?control entry cursor in
      let origin=match Pattern_alias.find name (Theory.syntax theory).patterns with
        | Some alias -> Some alias.range
        | None -> Option.bind (declaration_of theory name) (fun notation -> notation.Mixfix.origin) in
      current_locations entry cursor (Option.to_list origin)
  | found, _ -> found

and underlying ?control entry ({text; offset; _} as cursor) =
  let theory = context ?control entry cursor in
  match identifier text offset with
  | None -> []
  | Some (name, range) ->
      let origins = if bundle_reference text range.start then
          Option.fold ~none:[] ~some:(fun (info : Theory.bundle_info) -> info.bundle_origins) (bundle_info theory name)
        else match occurrence entry range with
        | Some (Parser.Variable _) | Some (Type_variable _) -> []
        | Some (Type_alias (name, _)) ->
            Option.fold ~none:[] ~some:(fun entry -> [entry.Type_alias.range])
              (Type_alias.find name (Theory.syntax theory).type_aliases)
        | Some (Constant name | Type_constructor name | Fact name) -> locations theory (Ident.of_string name)
        | Some (Notation _ | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _) -> []
        | None -> locations theory name in
      current_locations entry cursor origins

(** The notation in scope at the cursor: each declaration's name, kind,
    source text and, where it was written, location. *)
let visible_pattern theory name =
  not (List.mem name (Namespace.hidden (Theory.scope theory)))

let syntax ?control entry cursor =
  let theory = context ?control entry cursor in
  let visible = Notation.mixfixes (Notation.in_scope (Theory.scope theory) (Theory.syntax theory).notation) in
  let current_location = current_location entry cursor in
  List.map (fun notation ->
      let kind = match notation.Mixfix.expansion with
        | Term _ -> "notation" | Type _ -> "type notation" | Equations _ -> "translated notation"
        | Production category -> "syntax of " ^ category | Pattern _ -> "pattern" | Cases _ -> "case analysis" in
      let text = match notation.origin with
        | Some origin -> Source.slice origin
        | None when Foundation.logical theory {kind = Notation; name = notation.name} -> "part of the logic's own syntax"
        | None -> "notation " ^ Ident.to_string notation.name in
      {Query_result.name = Ident.to_string notation.name; kind; text;
       location = Option.bind notation.origin current_location})
      visible @ List.filter_map (fun (name, alias) ->
          if not (visible_pattern theory name) then None else
          Some {Query_result.name; kind = "pattern alias"; text = Source.slice alias.Pattern_alias.range;
                location = current_location alias.range})
        (Pattern_alias.bindings (Theory.syntax theory).patterns)

(* Classes, types and constants are global, so one reached only through a
   private import still resolves here; its documentation is its declaring
   theory's, which no import makes visible. *)
let documentation_of theory (entity : Documentation.entity) =
  (* A hidden theory can document only a class, a type or a constant. *)
  match[@warning "-4"] Theory.documentation theory entity, entity.kind with
  | Some documentation, _ -> Some documentation
  | None, (Class | Type | Constant) ->
      List.find_map (fun (_, declared) -> Theory.documentation declared entity) (Theory.hidden theory)
  | None, _ -> None

(* Where a declaration was written; failing that, where it was documented,
   which is immediately before it. *)
let entity_definition entry (entity : Documentation.entity) =
  let theory = entry.theory in
  let written = match entity.kind with
    | Fact -> Option.fold ~none:[] ~some:(fun (fact : Theory.fact) -> fact.origins) (find_fact theory entity.name)
    | Type when Type_alias.mem (Ident.to_string entity.name) (Theory.syntax theory).type_aliases ->
        [(Option.get (Type_alias.find (Ident.to_string entity.name) (Theory.syntax theory).type_aliases)).range]
    | Constant | Type -> locations theory entity.name
    | Notation -> (match Pattern_alias.find (Ident.to_string entity.name) (Theory.syntax theory).patterns with
        | Some alias -> [alias.range]
        | None -> Option.to_list (Option.bind (declaration_of theory (Ident.to_string entity.name)) (fun notation -> notation.Mixfix.origin)))
    | Bundle -> Option.fold ~none:[] ~some:(fun (info : Theory.bundle_info) -> info.bundle_origins) (bundle_info theory entity.name)
    | Mapping -> Option.to_list (Option.bind
        (Target_mapping_registry.find (Theory.environment theory).target_mappings entity.name)
        (fun entry -> (Target_mapping_package.description entry).origin))
    | Theory | Class | Locale | Interpretation | Module | Method | Derivation | Registration | Reflection | Rule_set -> [] in
  let origins = match written with
    | [] -> Option.to_list (Option.map (fun documentation -> Documentation.span (Documentation.source documentation))
                              (documentation_of theory entity))
    | written -> written in
  origins

let documentation entry (entity : Documentation.entity) =
  Option.map Hover_markdown.render (documentation_of entry.theory entity)

let classifier theory occurrences allowances =
  (* Build the token index once per semantic-token request, rather than scanning
     all elaboration observations once for every token. *)
  let index = Hashtbl.create 256 in
  let add (range : Source.range) kind =
    let previous = Option.value ~default:[] (Hashtbl.find_opt index range.start) in
    Hashtbl.replace index range.start ((range, kind) :: previous) in
  List.iter (fun (occurrence : Parser.occurrence) ->
      (* A cited fact keeps the colour of the proof text around it. *)
      let kind : Source_features.token_type option = match occurrence.kind with
        | Variable _ -> Some Variable | Type_variable _ | Type_constructor _ | Type_alias _ -> Some Type
        | Constant name -> Some (if Datatype_registry.is_constructor (Theory.syntax theory).datatypes name then Enum_member else Function)
        | Notation _ -> Some Operator
        | Fact _ | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _ -> None in
      Option.iter (fun kind ->
          let candidates = tokens occurrence.range in
          let first = Array.find_opt (shows_occurrence occurrence) candidates in
          Option.iter (fun token -> add token.Lexer.range kind) first) kind) occurrences;
  (* A member's pragma is read by the declaration's parser, so only its
     result says where one is. *)
  List.iter (fun allowed -> List.iter (fun (_, (pragma : Pragma.t)) ->
      Array.iter (fun (token : Lexer.token) -> add token.range Source_features.Decorator) (tokens pragma.range))
      allowed) allowances;
  Datatype_registry.datatypes (Theory.syntax theory).datatypes |> List.iter (fun (_, datatype) ->
      List.iter (fun constructor -> List.iter (fun range -> add range Source_features.Enum_member)
          (constructor_origins theory constructor.Datatype_registry.name)) datatype.Datatype_registry.constructors);
  fun (token : Lexer.token) ->
    let candidates = Option.value ~default:[] (Hashtbl.find_opt index token.range.start)
      |> List.filter_map (fun (range, kind) ->
          if range.Source.source == token.range.source && range.stop = token.range.stop then Some kind else None)
      |> List.sort_uniq compare in
    match candidates with [kind] -> Some kind | _ -> None

let classify entry source =
  let classify = classifier entry.theory (occurrences entry)
      (List.map (fun (result : Theory_document.result) -> result.allowed) entry.results) in
  (* A token of a newer text is classified as the token it was in the
     checked text, unless it lies in or across the edited region. *)
  match entry.checked_source, align entry source with
  | Some checked, Shifted {prefix; old_suffix; delta} ->
      let new_suffix = old_suffix - delta in
      let back offset = if offset <= prefix then Some offset else if offset >= new_suffix then Some (offset + delta) else None in
      fun (token : Lexer.token) ->
        if token.range.start < new_suffix && token.range.stop > prefix then None
        else (match back token.range.start, back token.range.stop with
            | Some start, Some stop -> classify {token with range = Source.range checked start stop}
            | _ -> None)
  | (Some _ | None), (Same | Shifted _) -> classify

let classify_presentation (presentation : Theory_document.Presentation.t) =
  classifier presentation.theory
    (List.concat_map (fun (result : Theory_document.Presentation.result) -> result.occurrences) presentation.results)
    (List.map (fun (result : Theory_document.Presentation.result) -> result.allowed) presentation.results)

(** A hover shows what the cursor names, as Graded source, and then the
    documentation of the declaration it names, if any. *)
let hover_markdown ?documentation signature =
  Hover_markdown.fence ~language:"graded" signature
  ^ Option.fold ~none:"" ~some:(fun documentation -> "\n\n---\n\n" ^ Hover_markdown.render documentation) documentation

let markdown value range = Some {Query_result.value; range}

(* Documentation is read from the whole checked theory, where its
   references are resolved. *)
let entity_hover entry (entity : Documentation.entity) signature range =
  markdown (hover_markdown ?documentation:(Theory.documentation entry.theory entity) signature) range

let fact_signature theory (fact : Theory.fact) =
  Option.fold ~none:(Entity_signature.text (Entity_signature.fact theory fact))
    ~some:Source.slice fact.written

(** The theory an [import] declaration names at the cursor. *)
let import_at entry cursor =
  let offset = view_offset entry cursor in
  List.find_map (fun ({path; site; _} : Theory_syntax.import) ->
      if site.start <= offset && offset <= site.stop then Some path else None) entry.imports

(* The inline code spans of Markdown, in order. *)
let inline_code markdown =
  let folder = Cmarkit.Folder.make ~inline:(fun _ spans -> function
      | Cmarkit.Inline.Code_span (span, _) -> Cmarkit.Folder.ret (Cmarkit.Inline.Code_span.code span :: spans)
      | _ -> Cmarkit.Folder.default) () in
  List.rev (Cmarkit.Folder.fold_doc folder [] (Cmarkit.Doc.of_string markdown))

(* Each inline code span of [markdown] as a term of [theory], written as it
   is and annotated as goal terms are, or [Null] where it does not read as
   one. Spans are parsed and elaborated only, never proved, and the work is
   bounded by the text alone, whatever the machine's load: past the first
   [code_span_limit] spans, a span longer than [code_span_length] bytes, or
   one that would take the bytes parsed for the reply past
   [code_span_budget], is [Null]. [cancelled] is the request's
   cancellation. *)
let code_span_limit = 64
let code_span_length = 512
let code_span_budget = 4096

let code_spans ?cancelled theory markdown =
  let options = editor_options theory in
  let type_text ty = Printer.string_of_type_in options (Theory.scope theory) ty in
  let parsed = ref 0 in
  List.mapi (fun index code ->
      let length = String.length code in
      if index >= code_span_limit || length > code_span_length || !parsed + length > code_span_budget
         || String.trim code = "" then None
      else
        let () = parsed := !parsed + length in
        let source = Source.make ~uri:"graded:documentation" ~version:0 code in
        let found = ref [] in
        match Parser.parse_term_range (Theory.syntax theory) ~scope:(Theory.scope theory) ?cancelled
                ~on_occurrences:(fun occurrences ->
                    found := List.filter (fun occurrence -> not (Notation_availability.written occurrence)) occurrences @ !found)
                (Source.whole source) with
        | Ok term ->
            let types = List.map (fun v -> let name, ty = Syntax.destruct_variable v in name, type_text ty) (variables term) in
            Some (annotated theory ~types (code, !found))
        | Error _ -> None) (inline_code markdown)

let entity_markdown ?cancelled entry (entity : Documentation.entity) =
  (* A fact has its own signature; every other kind has a described one. *)
  let[@warning "-4"] signature = match entity.kind with
    | Fact -> Option.map (fact_signature entry.theory) (fact entry.theory entity.name)
    | _ -> Option.map Entity_signature.text (Entity_signature.describe entry.theory entity) in
  Option.map (fun signature ->
      let value = hover_markdown ?documentation:(Theory.documentation entry.theory entity) signature in
      {Query_result.value; code_spans = code_spans ?cancelled entry.theory value}) signature

let hover ?control entry ({text; source; offset} as cursor) =
  let theory = context ?control entry cursor in
  match notation_at entry cursor with
  | Some (name, range) ->
      entity_hover entry {kind = Notation; name = Ident.of_string name}
        (Entity_signature.text (Entity_signature.notation theory name)) range
  | None ->
  match identifier text offset with
  | None -> None
  | Some (_, range) when Option.is_some (import_at entry cursor) ->
      let name = Option.get (import_at entry cursor) in
      (* A directory theory is read for what it gathers: its public imports. *)
      let reexports = Namespace.exports (Theory.scope entry.theory)
        |> List.find_map (fun (theory, targets) -> if Theory_name.components theory = Theory_name.components name then Some targets else None)
        |> Option.fold ~none:"" ~some:(fun targets ->
            "\n// Re-exports " ^ String.concat ", " (List.map Theory_name.to_string targets)) in
      entity_hover entry (Documentation.theory_entity name) ("theory " ^ Theory_name.to_string name ^ reexports) range
  | Some (name, range) ->
      let selected = snapshot ?control entry cursor in
      let abbreviation = range.start > 0 && (Source.text source).[range.start - 1] = '?' in
      let statements ?(fixed = []) theorems = String.concat "\n" (List.map (fun theorem ->
          render ~fixed theory (Kernel.conclusion theorem) ^ "  [" ^ World_name.name (Kernel.grade theorem) ^ "]") theorems) in
      let local = if abbreviation then
          Option.bind selected (fun snapshot -> Option.bind snapshot.context (fun context ->
              Option.map (fun value -> "?" ^ Ident.to_string name ^ " = " ^ render theory value)
                (List.assoc_opt (Ident.to_string name) context.term_bindings)))
        else
          let variables, facts = local_context selected in
          match List.assoc_opt (Ident.to_string name) facts with
          | Some theorems -> Some (statements ~fixed:variables theorems)
          | None -> List.find_map (fun variable ->
              let n, ty = Syntax.destruct_variable variable in
              if n = Ident.to_string name then Some (n ^ " : " ^ Printer.string_of_type (Printer.options (Theory.syntax theory)) ty) else None) variables in
      let syntax = Theory.syntax theory in
      let named : (Documentation.entity option * string) option =
        if bundle_reference text range.start then
          Option.map (fun (info : Theory.bundle_info) -> Some {Documentation.kind = Bundle; name = info.bundle_name},
                                                         describe_bundle theory info) (bundle_info theory name)
        else match local with
        | Some signature -> Some (None, signature)
        | None when abbreviation -> None
        | None ->
        match occurrence entry range with
        | Some (Type_alias (canonical, arguments)) ->
            let description = match arguments with
              | Some arguments -> Entity_signature.alias_occurrence theory canonical arguments
              | None -> Entity_signature.type_alias theory canonical in
            Option.map (fun description -> Some {Documentation.kind=Type; name=Ident.of_string canonical},
                Entity_signature.text description) description
        | Some (Type_constructor canonical) ->
            let kind : Documentation.kind = if Theory.resolve_entities theory (Some Class) (Ident.of_string canonical) = [] then Type else Class in
            Some (Some {kind; name = Ident.of_string canonical},
                  (if kind = Class then "class " else "type ") ^ canonical)
        | Some (Fact canonical) ->
            Option.map (fun (fact : Theory.fact) -> Some (fact_entity theory fact), fact_signature theory fact)
              (fact theory (Ident.of_string canonical))
        | Some (Variable _ | Type_variable _ | Constant _ | Notation _ | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _) | None ->
        match fact theory name with
        | Some fact -> Some (Some (fact_entity theory fact), fact_signature theory fact)
        | None ->
            let constants = Kernel.constants (Theory.signature theory) in
            let exists key = Term_alias.mem key syntax.aliases || List.mem_assoc key constants in
            match (try Namespace.resolve (Theory.scope theory) ~exists name with Refusal.Refused _ -> None) with
            | Some name -> Some (Some {kind = Constant; name},
                                 Entity_signature.text (Option.get (Entity_signature.constant theory (Ident.to_string name))))
            | None ->
                (* A declaration's own name, and a name that is not a term,
                   is looked up in the whole theory as seen from here. *)
                let whole = Theory.with_scope entry.theory (Theory.scope theory) in
                (* Only these kinds have a signature of their own. *)
                match[@warning "-4"] Theory.resolve_entities whole None name with
                | {kind = Fact; name} as entity :: _ ->
                    Option.map (fun found -> Some entity, fact_signature whole found) (fact whole name)
                | {kind = Constant; name} as entity :: _ ->
                    let canonical = Ident.to_string name in
                    Some (Some entity, Option.fold ~none:canonical ~some:Entity_signature.text
                                         (Entity_signature.constant whole canonical))
                | ({kind = Type | Rule_set; _} as entity) :: _ ->
                    Some (Some entity, Entity_signature.text (Option.get (Entity_signature.describe whole entity)))
                | entity :: _ -> Some (Some entity, Documentation.kind_name entity.kind ^ " " ^ Ident.to_string entity.name)
                | [] -> None in
      match named with
      | Some (Some entity, signature) -> entity_hover entry entity signature range
      | Some (None, signature) -> markdown (hover_markdown signature) range
      | None when abbreviation -> None
      | None -> match List.assoc_opt (Ident.to_string name) (Proof_method.documentation @ Fact_expression.documentation) with
        | None -> None
        | Some text -> markdown (Hover_markdown.escape text) range

let completion_item_kind = function
  | Method_name | Macro_name -> 2 | Fact_name -> 3 | Local_name -> 6 | Type_name -> 7 | Bundle_name -> 9
  | Pattern_name -> 20 | Transformation_name -> 14 | Constant_name -> 21

(* The order in which completion offers candidates, and so which of them
   survive truncation: names the cursor's proof context binds first, then the
   method and fact-transformation vocabulary, then the theory's declarations,
   whose number grows with every imported theory. *)
let candidate_rank = function
  | Local_name -> 0
  | Method_name | Macro_name | Transformation_name -> 1
  | Pattern_name | Fact_name | Constant_name | Type_name | Bundle_name -> 2

(* Every candidate a theory offers whatever the cursor's proof state, and
   their names; building this list and table per keystroke walked every
   declaration of every import. *)
let completion_index view theory =
  match view.completion_index with
  | Some index when index.of_theory == theory -> index
  | _ ->
      let facts = List.map (fun (name, _) -> Ident.to_string name, Fact_name) (Theory.fact_index theory) in
      let constants = List.map (fun (name, _) -> name, Constant_name) (Kernel.constants (Theory.signature theory)) in
      let aliases = List.map (fun (name, _) -> name, Constant_name) (Term_alias.bindings (Theory.syntax theory).aliases) in
      let types = List.map (fun (name, _) -> name, Type_name) (Kernel.types (Theory.signature theory))
        @ List.map (fun (name, _) -> name, Type_name) (Type_alias.bindings (Theory.syntax theory).type_aliases) in
      let methods = List.map (fun (name, _) -> name, Method_name) Proof_method.documentation
                    @ List.map (fun name -> Ident.to_string name, Macro_name) (Theory.macro_names theory) in
      let declarations = methods @ List.map (fun (name, _) -> name, Transformation_name) Fact_expression.documentation
        @ List.filter_map (fun (name, _) -> if visible_pattern theory name then Some (name, Pattern_name) else None)
            (Pattern_alias.bindings (Theory.syntax theory).patterns)
        @ facts @ constants @ aliases @ types in
      let known = Hashtbl.create 4096 in
      List.iter (fun (name, _) -> Hashtbl.replace known name ()) declarations;
      let index = {of_theory = theory; declarations; known} in
      view.completion_index <- Some index;
      index

let completion ?control entry ({text; source; offset} as cursor) =
  let theory = context ?control entry cursor in
  let range = match word text offset with
    | Some (_, range) -> range
    | None -> Source.range source offset offset in
  let abbreviation = range.start > 0 && (Source.text source).[range.start - 1] = '?' in
  let including = bundle_reference text range.start in
  let contextual, declared, known =
    if abbreviation then
      (match snapshot ?control entry cursor with
       | Some {context = Some context; _} -> List.filter_map (fun (name, _) ->
           if name = "..." then None else Some (name, Local_name)) context.term_bindings
       | _ -> []), [], None
    else if including then List.map (fun name -> Ident.to_string name, Bundle_name) (Theory.bundle_names theory), [], None
    else
      let index = completion_index entry theory in
      let variables, local_facts = local_context (snapshot ?control entry cursor) in
      let locals = List.map (fun v -> fst (Syntax.destruct_variable v), Local_name) variables
          @ List.map (fun (name, _) -> name, Local_name) local_facts in
      locals, index.declarations, Some index.known in
  let candidates = contextual @ declared in
  let prefix = String.sub (Source.text source) range.start (offset - range.start) in
  let contextual_names = Hashtbl.create 64 in
  List.iter (fun (name, _) -> Hashtbl.replace contextual_names name ()) contextual;
  let exists key = Hashtbl.mem contextual_names key
                   || Option.fold ~none:false ~some:(fun known -> Hashtbl.mem known key) known in
  (* A label is the name, its basename, or an alias followed by a suffix of
     the name, so the prefix rules out most candidates before any of them is
     shortened, sorted or rendered. *)
  let scope_aliases = Namespace.aliases (Theory.scope theory) in
  let through_alias = List.exists (fun (alias, _) ->
      String.starts_with ~prefix alias || String.starts_with ~prefix:(alias ^ ".") prefix) scope_aliases in
  let plausible (name, _) =
    let basename = match String.rindex_opt name '.' with
      | Some index -> String.sub name (index + 1) (String.length name - index - 1) | None -> name in
    through_alias || String.starts_with ~prefix name || String.starts_with ~prefix basename in
  let candidates = List.filter plausible candidates
    |> List.sort_uniq (fun (name, kind) (name', kind') ->
        compare (candidate_rank kind, name, kind) (candidate_rank kind', name', kind')) in
  let rec suffix prefix path = match prefix, path with
    | [], rest -> Some rest
    | p :: ps, x :: xs when p = x -> suffix ps xs
    | _ -> None in
  let item (name, kind) =
    try
      let id = Ident.of_string name in
      let short = Namespace.shorten (Theory.scope theory) ~exists id |> Ident.to_string in
      let aliases = scope_aliases |> List.filter_map (fun (alias, target) ->
          match suffix (Ident.components target) (Ident.components id) with
          | Some (_ :: _ as rest) ->
              let candidate = Ident.make (alias :: rest) in
              if Namespace.resolve (Theory.scope theory) ~exists candidate = Some id then Some (Ident.to_string candidate) else None
          | _ -> None) in
      let labels = List.filter (String.starts_with ~prefix) (short :: name :: aliases)
          |> List.sort_uniq (fun a b -> let c = compare (String.length a) (String.length b) in if c = 0 then String.compare a b else c) in
      match labels with [] -> None | label :: _ ->
      (* Documentation is rendered only for the item the client resolves;
         the item says what to resolve and where. *)
      let entity : Documentation.kind option = match kind with
        | Pattern_name -> Some Notation | Fact_name -> Some Fact | Constant_name -> Some Constant | Bundle_name -> Some Bundle | Macro_name -> Some Method
        | Type_name -> Some (if Theory.resolve_entities theory (Some Class) id = [] then Type else Class)
        | Local_name | Method_name | Transformation_name -> None in
      let documentation = if including then Some "Declaration bundle; use include to activate its declarations."
        else List.assoc_opt name (Proof_method.documentation @ Fact_expression.documentation) in
      Some {Query_result.label; kind = completion_item_kind kind; detail = name;
            documentation = Option.map Hover_markdown.escape documentation;
            data = Option.map (fun kind ->
                {Query_result.uri = Source.uri source; kind = Documentation.kind_name kind; name}) entity;
            range}
    with Refusal.Refused _ -> None in
  (* Only the first 500 items in rank order are sent; one more shows the list
     is incomplete. *)
  let rec collect count acc = function
    | rest when count = 500 -> List.rev acc, List.exists (fun candidate -> Option.is_some (item candidate)) rest
    | [] -> List.rev acc, false
    | candidate :: rest -> match item candidate with
      | None -> collect count acc rest
      | Some value -> collect (count + 1) (value :: acc) rest in
  let items, incomplete = collect 0 [] candidates in
  {Query_result.incomplete; items}

let outline entry source =
  let facts = Theory.fact_index entry.theory |> List.concat_map (fun (name, origins) ->
      List.filter_map (fun origin ->
          if origin.Source.source != source then None
          else Some (origin, Ident.to_string name, None)) origins) in
  (* A failed document also retains its unchecked syntax. Only the commands
     paired with results belong to the current checked outline. *)
  let rec headings acc commands results = match commands, results with
    | command :: commands, _ :: results ->
        (* Only a heading opens a section. *)
        let[@warning "-4"] acc = match command.Theory_syntax.node with
          | Heading (level, title) when command.range.source == source ->
              (command.range, title, Some level) :: acc
          | _ -> acc in
        headings acc commands results
    | _ -> acc in
  let items = headings facts entry.commands entry.results
      |> List.sort (fun (a, name_a, _) (b, name_b, _) ->
          let order = Int.compare a.Source.start b.Source.start in
          if order = 0 then String.compare name_a name_b else order) in
  let depth = function Theory_syntax.Section -> 1 | Subsection -> 2 | Subsubsection -> 3 in
  let _, symbols = List.fold_left (fun (parents, symbols) (range, name, level) ->
      let parents = match level with
        | None -> parents
        | Some level -> List.filter (fun (parent, _) -> depth parent < depth level) parents in
      let container = match parents with [] -> None | (_, title) :: _ -> Some title in
      let symbol = {Query_result.name; kind = (if Option.is_some level then 3 else 12); location = range; container} in
      let parents = match level with None -> parents | Some level -> (level, name) :: parents in
      parents, symbol :: symbols) ([], []) items in
  List.rev symbols

let symbols entry source = match entry.checked_source with
  | Some checked when checked != source ->
      let current = current_location_in entry source in
      List.filter_map (fun (symbol : Query_result.symbol) ->
          Option.map (fun location -> {symbol with location}) (current symbol.location)) (outline entry checked)
  | Some _ | None -> outline entry source

(* LSP SymbolKind: namespace, class, interface, constant, function; anything
   else a variable. *)
(* The protocol has no number for the remaining kinds, which show as a variable. *)
let[@warning "-4"] symbol_kind : Documentation.kind -> int = function
  | Locale -> 3 | Type -> 5 | Class -> 11 | Fact -> 12 | Constant -> 14 | _ -> 13

(* Of what one block of documentation documents, the declaration it is
   about: a locale, then a class, a type, a constant, a fact. *)
let about entities =
  (* Declarations rank first; every other kind follows them. *)
  let[@warning "-4"] rank (entity : Documentation.entity) = match entity.kind with
    | Locale -> 0 | Class -> 1 | Type -> 2 | Constant -> 3 | Fact -> 4 | _ -> 5 in
  match List.stable_sort (fun a b -> compare (rank a) (rank b)) entities with
  | entity :: _ -> Some entity
  | [] -> None

let workspace_symbols views query =
  let words = List.filter (fun word -> word <> "") (String.split_on_char ' ' (String.lowercase_ascii query)) in
  let wanted, names = List.partition (fun word -> word.[0] = '#') words in
  let wanted = List.map (fun word -> String.sub word 1 (String.length word - 1)) wanted in
  let tagged written = List.for_all (fun prefix ->
      List.exists (fun tag -> String.starts_with ~prefix (String.lowercase_ascii (Documentation.tag_to_string tag))) written) wanted in
  let named (entity : Documentation.entity) =
    let name = String.lowercase_ascii (Ident.to_string entity.name) in
    List.for_all (Text.contains name) names in
  let symbols = List.concat_map (fun entry ->
      let rec checked acc commands results = match commands, results with
        | (command : Theory_syntax.command) :: commands, (result : Theory_document.result) :: results ->
          let written entity = match Theory.documentation entry.theory entity with
            | Some documentation -> Documentation.tags documentation
            | None -> [] in
          (* A tag filter lists each tagged block once. *)
          let entities = if wanted = [] then result.declared
            else List.filter_map (fun (entities, documentation) ->
                if Documentation.tags documentation = [] then None else about entities) result.documented in
          let symbols = List.filter_map (fun (entity : Documentation.entity) ->
              let tags = written entity in
              if not (named entity && tagged tags) then None
              else
                let container = String.concat " " (Theory_name.to_string (Theory.name entry.theory)
                                                   :: List.map (fun tag -> "#" ^ Documentation.tag_to_string tag) tags) in
                Some {Query_result.name = Ident.to_string entity.name; kind = symbol_kind entity.kind;
                      location = command.range; container = Some container})
            entities in
          checked (List.rev_append symbols acc) commands results
        | _ -> List.rev acc in
      checked [] entry.commands entry.results) views in
  List.filteri (fun index _ -> index < 500) symbols

let theory view = view.theory
