[@@@warning "+4"]

(** Structured commands are untrusted proof-state transformations. The original
    obligation remains attached to every proof state, including nested blocks. *)
type phase = Before | After | Failed | Finalised of World.t

type context_snapshot = {
  language : Theory.t;
  goal_free : bool;
  variables : Kernel.term list;
  local_parameters : Kernel.term list;
  facts : (string * Kernel.thm list) list;
  current : Kernel.thm list;
  chained : Kernel.thm list;
  calculation : Proof_calculation.t;
  cases : string option list;
  deferred_goals : int list;
  abbreviations : (string * Kernel.term) list;
  term_bindings : (string * Kernel.term) list;
  enclosing_claim : Kernel.term option;
}
(** The persistent structured context, including inputs waiting for the next
    claim. It is an observation, not a proof certificate. *)

type frame = {
  state : Proof_state.t;
  goal_free : bool;
  context : Proof_context.t;
  chain : Fact_value.t list;
  calculation : Proof_calculation.t;
  theory : Theory.t;
  base_theory : Theory.t;
  base_context : Proof_context.t;
  (* The context in which the block's obligations were split. [case] and
     [next] rebuild each branch from it, so a branch's facts, [this] and
     unnamed facts never reach its siblings. *)
  abbreviations : (string * Kernel.term) list;
  base_abbreviations : (string * Kernel.term) list;
  case_labels : string list;
  anonymous_serial : int;
  introduced : Kernel.term list;
  (* The parameters fixed for the block without the author's naming them:
     by its initial method, as [intro] fixes the variable of a universal
     goal, or on entering a case, as [case Zero] fixes a variable the
     induction generalised. A [fix] of one by its name names it. *)
  introducer : string;
  (* What fixed them, as a diagnostic names it. *)
  renamable : Kernel.term list;
  (* Those of them the method named after a rule's binder rather than one
     of the goal's, as [intro] names the member of [s ⊆ t] after
     [subset_intro]'s: the author has not named them, and a [fix] of a new
     name, where the goal has no parameter left, renames the first. *)
}

type continuation = frame

type snapshot = {
  range : Source.range;
  proof : Source.range;
  phase : phase;
  focused : bool;
  omitted : int;
  goals : Tactics.goal list;
  context : context_snapshot option;
  continuation : continuation option;
}

type result = { theorem : Kernel.thm; snapshots : snapshot list; source_checked : bool }

(* What a run executes, and so what it ends with: a whole proof ends in its
   theorem, and a command block resumed in a continuation ends in the
   continuation after it, with the block's observations. *)
type _ mode =
  | Whole : result mode
  | Resumed : continuation -> (continuation * snapshot list) mode

type claim = { parent : continuation; command : Proof_text.t; hole : Source.range; child : continuation }
exception Captured of continuation * Source.range

exception Rejected of Diagnostic.t


let contextual_abbreviations ~goal_free context target bindings =
  let thesis = Proof_refine.conclusion context target in
  let ellipsis = match Proof_context.current context with
    | [th] -> (match Calculation_rules.endpoints (Kernel.conclusion th) with
        | Some (_, rhs) -> ["...", rhs] | None -> [])
    | _ -> [] in
  (if goal_free then [] else ["thesis", thesis; "case", thesis]) @ ellipsis @ bindings

let context_view ~goal_free ~abbreviations theory context chain calculation state =
    let target = match Proof_state.goals state with goal :: _ -> goal.w | [] -> Syntax.truth_term in
    {
    language = theory; goal_free;
    variables = Proof_context.variables context;
    local_parameters = List.filter (fun v -> not (Syntax.term_member v (Proof_context.variables (Proof_context.root context)))) (Proof_context.variables context);
    facts = Proof_context.facts context; current = Proof_context.current context; chained = Fact_value.theorems chain; calculation;
    cases = (if goal_free then [] else Proof_state.cases state);
    deferred_goals = (if goal_free then [] else Proof_state.deferred state); abbreviations;
    term_bindings = contextual_abbreviations ~goal_free:(goal_free || Proof_state.goals state = []) context target abbreviations;
    enclosing_claim = (if goal_free then None else match Proof_state.goals state with goal :: _ -> Some goal.w | [] -> None);
  }

let display ~goal_free context state = match (if goal_free then [] else Proof_state.goals state) with
    | goal :: rest -> Proof_context.goal context (Proof_refine.conclusion context goal.w) :: rest
    | [] -> []

(* The conjuncts of a claim's conjunction, each with its conclusion's label.
   {!Logic.conj_parts} returns exactly one part for each label, or refuses,
   so the pairing cannot be uneven. *)
let labelled_conjuncts labels theorem =
  List.combine labels (Logic.conj_parts (List.length labels) theorem)

(* The type variables a local claim's inference left open that are the
   claim's own: one it named as a type variable of the context, or of the
   facts chained into the claim, is that type rather than a new one. No fact
   of the proof can be about the rest, so a parameter at one of them is
   introduced at a type nothing can determine. The facts of the open locale
   are not the proof's: each is about type variables of its own, and one
   that happens to share a name with an open type says nothing of it. *)
let own_open_types ?(chained = []) theory context (claim : Statement.local) =
  if claim.open_types = [] then [] else
  let locale = Hashtbl.create 64 in
  List.iter (fun (name, ths) -> Hashtbl.replace locale name (List.map Kernel.conclusion ths)) (Theory.local_facts theory);
  let from_locale (name, ths) = match Hashtbl.find_opt locale name with
    | Some conclusions -> List.for_all (fun th -> List.exists (Kernel.alpha_equal (Kernel.conclusion th)) conclusions) ths
    | None -> false in
  let facts = List.filter (fun fact -> not (from_locale fact)) (Proof_context.facts context) in
  let known = List.concat_map (fun th -> Kernel.term_type_variables (Kernel.conclusion th))
      (List.concat_map snd facts @ chained)
    @ List.concat_map (fun v -> Kernel.type_variables (Kernel.type_of v)) (Proof_context.variables context) in
  List.filter (fun ty -> not (Syntax.type_member ty known)) claim.open_types

(* Isabelle's default rule for [proof] with no method: the first chained
   fact is eliminated when it is a disjunction, a conjunction or an
   existential (disjE, conjE, exE), and otherwise an equivalence is split
   into its two implications (iffI). The subgoals are implications and
   generalisations, which [assume] and [fix] then meet. Other goals are left
   as they are: implications and generalisations are introduced by [assume]
   and [fix] themselves. *)
let default_rule facts (goal : Tactics.goal) =
  let open Syntax in
  let c = goal.w in
  let sub w = {goal with Tactics.w} in
  match List.map (fun th -> th, Kernel.conclusion th) facts with
  | (th, t) :: _ when is_disjunction t ->
      let a, b = destruct_disjunction t in
      [sub (make_implication (a, c)); sub (make_implication (b, c))],
      (function
        | [left; right] -> Logic.disj_cases th (Logic.modus_ponens left (Conversion.assumption a)) (Logic.modus_ponens right (Conversion.assumption b))
        | _ -> Internal_error.violated "a justification expecting two theorems received another number")
  | (th, t) :: _ when is_conjunction t ->
      let a, b = destruct_conjunction t in
      [sub (make_implication (a, make_implication (b, c)))],
      (fun ths -> Logic.modus_ponens (Logic.modus_ponens (Tactics.one_just ths) (Logic.left_conjunct th)) (Logic.right_conjunct th))
  | (th, t) :: _ when is_exists t ->
      let x, body = destruct_exists t in
      let avoid = goal.ctx @ Kernel.free_variables c @ Kernel.free_variables t @ Tactics.assumption_frees goal.asl in
      let x' = Kernel.variant avoid x in
      let body' = Kernel.substitute [ (x', Kernel.to_variable x) ] body in
      [sub (make_forall (x', make_implication (body', c)))],
      (fun ths -> Logic.choose x' th (Logic.modus_ponens (Logic.specialise x' (Tactics.one_just ths)) (Conversion.assumption body')))
  | _ ->
      match Syntax.as_equation c with
      | Some (a, b) when Kernel.type_equal (Kernel.type_of a) Kernel.prop_type ->
          [sub (make_implication (a, b)); sub (make_implication (b, a))],
          (function [forwards; backwards] -> Logic.implication_antisymmetry_rule forwards backwards
                  | _ -> Internal_error.violated "a justification expecting two theorems received another number")
      | _ -> [goal], Tactics.one_just

(* What every command of one check shares: the request and its running
   counters. *)
type checker = {
  observe : bool;
  capture : bool;
  certificates : (Source.range * Kernel.thm) list;
  max_steps : int;
  extensions : Proof_method.extension list option;
  control : Search_control.t;
  cancelled : unit -> bool;
  prelude : Tactics.tactic option;
  own : string list;  (* The labels the prelude binds for the declaration itself. *)
  on_occurrences : (Parser.occurrence list -> unit) option;
  on_alternatives : (Proof_script.t * bool -> unit) option;
  signature : Kernel.signature;
  validation : Proof_state.validation;
  steps : int ref;
  snapshots : snapshot list ref;
  snapshot_count : int ref;
  omitted_snapshots : int ref;
  current_goals : Tactics.goal list ref;
  unnamed : int ref;
}

(* One command being checked and what its proof block has established. *)
type command_scope = {
  checker : checker;
  depth : int;
  proof_range : Source.range;
  frame : frame;
  step : Proof_text.step;
  abbreviations : (string * Kernel.term) list;  (* Those in scope of the command, with [thesis] and [...]. *)
  target : Kernel.term;
  claim_thesis : Kernel.term option;
  goal_free : bool;
}

let reject ?(details = []) code range message =
  let diagnostic = Diagnostic.error ~code ~phase:Diagnostic.Proof range message in
  raise (Rejected {diagnostic with details})

let exhausted range message =
  raise (Rejected (Diagnostic.exhaustion ~code:Diagnostic.Proof_resource ~phase:Diagnostic.Proof range message))

let protect ?(code = Diagnostic.Proof_structured) range action =
  try action () with Refusal.Refused {reason = message; _} -> reject code range message

let unwrap = function Ok value -> value | Error diagnostic -> raise (Rejected diagnostic)

let record {observe; snapshots; snapshot_count; omitted_snapshots; current_goals; _} ?context ?continuation proof range phase focused goals =
  current_goals := goals;
  if not observe then ()
  else if !snapshot_count >= 2048 then (
    incr omitted_snapshots;
    let retained = match !snapshots with _ :: retained -> retained | [] -> [] in
    snapshots := {range; proof; phase; focused; goals; context; continuation; omitted = !omitted_snapshots} :: retained)
  else (
    incr snapshot_count;
    snapshots := {range; proof; phase; focused; goals; context; continuation; omitted = 0} :: !snapshots)

let snapshot checker ~goal_free proof range phase state = record checker proof range phase false (if goal_free then [] else Proof_state.goals state)

let view {observe; _} ~goal_free ~abbreviations theory context chain calculation state =
  if observe then Some (context_view ~goal_free ~abbreviations theory context chain calculation state) else None

let method_ ({observe; max_steps; extensions; control; on_occurrences; on_alternatives; _} as checker) theory ~abbreviations ?finish ?context ?chained ?values ?on_induction ?premises proof state script =
  let report (event : Proof_method.observation) =
    record checker ?context proof event.range Before true [event.before];
    match event.after with
    | Some goals -> record checker ?context proof event.range After true goals
    | None -> record checker ?context proof event.range Failed true [event.before] in
  unwrap (Proof_method.execute ~abbreviations ?finish ~max_steps ?extensions ?chained ?values ?on_induction ?premises ~control ?observe:(if observe then Some report else None) ?on_occurrences ?on_alternatives theory state script)

let current range state = match Proof_state.goals state with
  | goal :: _ -> goal | [] -> reject Diagnostic.Proof_no_goal range "the proof has no remaining goal"

(* A citation by a qualified name is also reported as one a shorter
   spelling might write. *)
let cited {on_occurrences; _} ~shorter site (fact : Theory.fact) = Option.iter (fun report ->
    let name = Ident.to_string fact.name in
    let qualified = if String.contains (Source.slice site) '.' then [{Parser.range = site; kind = Qualified (name, Fact_name shorter)}] else [] in
    report ({Parser.range = site; kind = Fact name} :: qualified)) on_occurrences

let read_term {cancelled; on_occurrences; _} theory context ~abbreviations ?expected range =
  Parser.parse_term_range ~abbreviations ?expected ?on_occurrences ~cancelled (Theory.syntax theory)
    ~scope:(Theory.scope theory) ~fixed:(Proof_context.variables context) ~assumptions:(Proof_context.hypotheses context) range |> unwrap

(* The coherence premises of the sorts of a proof's variables, which the
   statement assumes as facts nobody names. *)
let coherence_at theory context =
  Proof_facts.coherence_facts (Theory.syntax theory) (Proof_context.variables context)
    (List.concat_map snd (Proof_context.facts context))

let read_facts ({control; cancelled; _} as checker) theory context ~abbreviations range =
  let references = Fact_expression.parse ~cancelled range |> unwrap in
  let resolve (reference : Fact_expression.t) = match Proof_context.find_values context (Ident.to_string reference.name) with
    | Some ths -> Some ths
    | None -> Option.map (fun ((fact : Theory.fact), omitted) ->
        if omitted <> [] then
          Proof_trace.event Proof_trace.Event "rule set members left out" (fun () ->
              Printf.sprintf "the rule set %s leaves out %d members above the grade %s"
                (Ident.to_string fact.name) (List.length omitted) (World_name.name (Proof_context.bound context)));
        let shorter () = Proof_facts.shorter_citation theory ~bound:(Proof_context.bound context)
            ~local:(fun name -> Option.is_some (Proof_context.find_values context name)) ~written:reference.name reference.site fact in
        cited checker ~shorter reference.site fact; fact.values)
        (Theory.cite theory ~bound:(Proof_context.bound context) reference.name) in
  (* As in Isar, ‹p› is a fact in scope that states p. *)
  let stated proposition =
    List.find_map (fun (_, values) -> List.find_opt (fun value ->
        Kernel.alpha_equal (Kernel.conclusion value.Fact_value.theorem) proposition) values)
      (("this", Proof_context.current_values context) :: Proof_context.values context) in
  try Proof_facts.evaluate_values ~elaboration_failure:(function Rejected _ | Refusal.Refused _ -> true | _ -> false) ~unknown:(fun name -> match Proof_cases.missing_prems_note ~bound:(fun case -> Option.is_some (Proof_context.find_values context case)) name with
          | Some note -> note | None -> Theory.unknown_fact theory name) ~syntax:(Theory.syntax theory) ~scope:(Theory.scope theory) ~calculation:(Theory.environment theory).calculation ~fixed:(Proof_context.variables context)
        ~coherence:(coherence_at theory context) ~stated
        ~mismatch:(Proof_report.premise_mismatch theory ~fixed:(Proof_context.variables context))
        ~control ~resolve ~term:(read_term checker theory context ~abbreviations) ~simplifier:(Theory.fact_simplifier theory) references
  with Proof_facts.Rejected diagnostic -> raise (Rejected diagnostic)

(* Facts chained into a goal meet it at its own dictionaries, and a fact
   stated over a sort meets it without the coherence premises the goal's
   context assumes too. *)
let chained_at theory context values =
  let dictionaries = Simp.dictionaries (Theory.fact_simplifier theory) in
  let syntax = Theory.syntax theory and fixed = Proof_context.variables context in
  let coherent = lazy (match coherence_at theory context with
    | [] -> dictionaries
    | facts -> Dictionary_matching.add_equations dictionaries facts) in
  let resolve th =
    let th = Proof_facts.resolve_dictionaries ~syntax ~fixed ~dictionaries th in
    match Proof_facts.premise_of th with
    | Some _ -> Proof_facts.discharge_coherence ~syntax ~fixed ~dictionaries:(Lazy.force coherent) th
    | None -> th in
  List.map (Fact_value.specialise resolve) values

let anonymous {unnamed; _} name = if name <> "" then name else (incr unnamed; Printf.sprintf "‹fact %d›" !unnamed)

(* Where a claim first writes a name as a whole word, or the claim itself
   when it does not. *)
let first_written (ranges : Source.range list) name =
  let word c = c = '_' || c = '\'' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')
               || Char.code c >= 0x80 in
  let in_range (range : Source.range) =
    let text = Source.slice range in
    let rec from start = match Text.find ~from:start text name with
      | None -> None
      | Some index ->
          let stop = index + String.length name in
          if (index = 0 || not (word text.[index - 1])) && (stop = String.length text || not (word text.[stop]))
          then Some (Source.range range.source (range.start + index) (range.start + stop))
          else from (index + 1) in
    from 0 in
  match List.find_map in_range ranges, ranges with
  | Some found, _ -> found
  | None, first :: _ -> first
  | None, [] -> invalid_arg "first_written: no range"

(* A local claim generalises the variables it does not find fixed. One
   whose name a constant of the theory's ancestry, or of an imported theory
   not opened, has at a compatible type is almost certainly that constant,
   misread because no import makes it visible: the claim is then more
   general than meant, and its proof can spend the theory's allowance
   searching before it fails far from the cause. It is refused before its
   proof runs. Only the ancestry is consulted, never the rest of a
   workspace, so that whether a claim is accepted depends on its theory's
   imports alone. A statement of a command is only warned about. *)
let refuse_misread theory ranges (claim : Statement.local) =
  List.iter (fun v ->
      let name, ty = Syntax.destruct_variable v in
      if Option.is_none (Theory.locale_name_hint theory name) then
        Option.iter (fun hint ->
            raise (Rejected (Diagnostic.error ~code:Diagnostic.Term_hidden_constant ~phase:Diagnostic.Elaboration
                               (first_written ranges name)
                               (hint ^ "; a local claim may not generalise a name so read: declare a variable meant \
                                        to share the name in the claim's for clause"))))
          (Theory.hidden_constant_hint ~ty ~flexible:claim.open_types theory name))
    claim.implicit_parameters

(* The parameters and every clause of one command are elaborated in a single
   inference session, so a type one clause fixes reaches the others. The
   goal's leading parameters are lexically in scope: a clause that names one
   fixes it, and every parameter before it, exactly as fix would, so that
   the condition speaks of that parameter instead of generalising over it
   inside the existential. *)
let claim_parameters {cancelled; on_occurrences; _} theory context ~abbreviations ~target ~chained declarations ranges =
  let range = match ranges with first :: _ -> first | [] -> invalid_arg "parameters: no proposition" in
  let declared = List.map fst declarations in
  let taken = List.map (fun v -> fst (Syntax.destruct_variable v)) (Proof_context.variables context) in
  let rec binders term =
    match (Syntax.as_forall term) with
    | Some (v, body) ->
        let name = fst (Syntax.destruct_variable v) in
        if List.mem name declared || List.mem name taken then [] else v :: binders body
    | None -> [] in
  let pending = if Proof_context.detached context then [] else binders (Proof_refine.conclusion context target) in
  let claim = Proof_statement.{parameters = declarations; assumptions = []; conclusions = List.map (fun range -> "", range) ranges} in
  let local = Parser.parse_local_claim ~abbreviations ?on_occurrences ~cancelled (Theory.syntax theory)
      ~scope:(Theory.scope theory) ~fixed:(Proof_context.variables context @ pending) ~assumptions:(Proof_context.hypotheses context) claim range |> unwrap in
  refuse_misread theory ranges local;
  let propositions = List.map snd local.conclusions in
  (* A parameter at a type variable of the claim's own is introduced at a
     type nothing determines: the step's methods look for a witness at
     every type, while the facts cited are at one of them, and the display
     prints neither. An annotation is the only thing that can say which
     type is meant, and an unused parameter has nothing else to say it. *)
  let own = own_open_types ~chained theory context local in
  List.iter2 (fun (name, annotation) v ->
      if annotation = None then
        if not (List.exists (Kernel.is_free_in v) propositions) then
          reject Diagnostic.Proof_obtain_type range ("give the unused parameter " ^ name ^ " a type")
        else if List.exists (fun ty -> Syntax.type_member ty own) (Kernel.type_variables (Kernel.type_of v)) then
          reject Diagnostic.Proof_obtain_type range (Proof_report.undetermined_parameter theory v own))
    declarations local.parameters;
  let named = snd (List.fold_left (fun (index, last) v ->
      index + 1, if List.exists (Kernel.is_free_in v) propositions then index + 1 else last) (0, 0) pending) in
  let context = List.fold_left Proof_context.fix context (List.filteri (fun index _ -> index < named) pending) in
  let fixed = Proof_context.variables context @ local.parameters in
  let propositions = List.map (fun p -> Statement.conclusion (Statement.make ~fixed p)) propositions in
  context, local.parameters, propositions

let update {frame; _} ?(theory = frame.theory) state context chain calculation =
  {frame with state; context; chain; calculation; theory}

(* A claim's goal in [context], with the facts chained into it. Each is a
   premise once: a chained fact the context's goal already carries as
   [this], as it does whatever [then], [from] and [with] chain, is not
   added again. *)
let local_goal {frame = {context; chain; _}; _} ?(context = context) proposition =
  let g = Proof_context.goal context proposition in
  let carried = Proof_context.current context in
  let added = List.filter_map (fun value ->
      let th = value.Fact_value.theorem in if List.memq th carried then None else Some ("", th)) chain in
  {g with asl = added @ g.asl}

let all_parameters (claim : Statement.local) = claim.parameters @ claim.implicit_parameters

let template (claim : Statement.local) body =
  Syntax.make_iterated_forall (all_parameters claim,
    List.fold_right (fun (_, p) body -> Syntax.make_implication (p, body)) claim.premises body)

let statement {step; _} (proof : Proof_text.t) = Source.range step.range.source step.range.start proof.range.start

let synchronise {checker = {control; signature; _}; frame = {context; _}; _} ?(hidden = []) ?(context = context) state =
  match Proof_state.goals state with
  | g :: _ ->
      (* Hidden labels are out of scope here: a presumption in its own
         deferred obligation, or a case's facts once [next] has left it.
         Their proofs remain available anonymously. *)
      let hidden = hidden @ Proof_state.hidden state in
      let g = if hidden = [] then g else
          {g with asl = List.map (fun (name, th) -> (if List.mem name hidden then "" else name), th) g.asl} in
      (* Refinement can introduce a premise with an anonymous label.
         Recover lexical names only for facts independently admissible in
         this remaining goal; branch-local assumptions cannot leak. The
         goal is indexed once, so recovery is linear in the facts. *)
      let labelled = Hashtbl.create (List.length g.asl) in
      List.iter (fun (name, _) -> Hashtbl.replace labelled name ()) g.asl;
      let premises = List.fold_left (fun set (_, th) -> Term_set.add (Kernel.conclusion th) set) Term_set.empty g.asl in
      let admissible th =
        List.for_all (fun h -> Term_set.mem h premises) (Kernel.hypotheses th)
        && List.for_all (fun v -> Syntax.term_member v g.ctx) (Kernel.context th)
        && World.leq (Kernel.grade th) g.bound in
      let retained = List.concat_map (fun (name, ths) ->
          Search_control.poll control;
          if name = "this" || name = "" || Hashtbl.mem labelled name || List.mem name hidden then [] else
          List.filter_map (fun th -> if admissible th then Some (name, th) else None) ths) (Proof_context.facts context) in
      (* The remaining goal was usually built from this context, and then
         still ends with its facts: those are inherited, not revalidated. *)
      Proof_context.create ~control ~base:context ~values:(("this", Proof_context.current_values context) :: Proof_context.values context)
        signature {g with asl = retained @ g.asl}
  | [] -> context

let apply_in_context ({checker = {control; _}; frame = {state; context; chain; theory; _}; step; _} as here) ?defer action =
  let tactic (g : Tactics.goal) =
    let inner = local_goal here (Proof_refine.conclusion context g.w) in
    let subgoals, justify = action inner in
    subgoals, (fun ths ->
      let th = Tactics.finalise inner (justify ths) in
      let th = List.fold_left (fun result fact ->
          if List.exists (Kernel.alpha_equal (Kernel.conclusion fact)) (Kernel.hypotheses result)
          then Conversion.cut_hypothesis fact result else result) th (Fact_value.theorems chain) in
      let th = Proof_context.export ~control context (Proof_context.root context) th in
      let goals, close = Proof_refine.close ~dictionaries:(Simp.dictionaries (Theory.fact_simplifier theory)) ~control th g in
      if goals <> [] then Refusal.refuse "structured refinement left an obligation";
      close []) in
  match defer with
  | Some hidden -> Proof_state.defer ~origin:step.range ~hidden tactic state
  | None -> Proof_state.apply ~origin:step.range tactic state

let spelling variable = fst (Syntax.destruct_variable variable)

let check_fix ({checker = {cancelled; on_occurrences; _}; frame = {state; context; chain; calculation; theory; _}; step; target; _} as here) declarations =
  let state, context, renamable, fixed_by_method = List.fold_left (fun (state, context, renamable, fixed_by_method) (name, annotation) ->
  let supplied = Option.map (fun range -> Parser.parse_type_range ?on_occurrences ~cancelled (Theory.syntax theory)
      ~scope:(Theory.scope theory) range |> unwrap) annotation in
  (* A fixed variable names the goal's next parameter, except in a
     free-standing block, whose variables are fresh. *)
  let rec dictionaries context =
    if Proof_context.detached context then context, Syntax.truth_term else
    let thesis = Proof_refine.conclusion context target in
    match (Syntax.as_forall thesis) with
    | Some (v, _) when Dictionary.class_of (Theory.syntax theory) (Kernel.type_of v) <> None
                      && not (Option.exists (Kernel.type_equal (Kernel.type_of v)) supplied) ->
        dictionaries (Proof_context.fix context v)
    | _ -> context, thesis in
  let context, thesis = dictionaries context in
  let inferred = match (Syntax.as_forall thesis) with
    | Some (v, _) -> Some (Kernel.type_of v) | None -> None in
  (* With no parameter left in the goal, a variable the initial method
     fixed is named by fixing it again, as [fix x] after [proof (intro)]. *)
  let introduced = if inferred <> None then None else
      List.find_opt (fun v -> spelling v = name
                              && Option.fold ~none:true ~some:(Kernel.type_equal (Kernel.type_of v)) supplied
                              && List.exists (Kernel.alpha_equal v) (Proof_context.variables context)) fixed_by_method in
  (* Otherwise a new name renames the first variable the method named
     after a rule's binder, as [fix a] after [proof (intro)] on [A ⊆ B]
     renames the member [subset_intro] calls [x]. *)
  let taken = List.exists (fun v -> spelling v = name) (Proof_context.variables context) in
  let renamed = if inferred <> None || introduced <> None || taken then None else
      List.find_opt (fun v -> Option.fold ~none:true ~some:(Kernel.type_equal (Kernel.type_of v)) supplied
                              && List.exists (Kernel.alpha_equal v) (Proof_context.variables context)) renamable in
  match introduced, renamed with
  | Some _, _ -> state, context, renamable, fixed_by_method
  | None, Some v ->
      let named = Kernel.make_variable (name, Kernel.type_of v) in
      let state = Proof_state.apply (Tactics.rename_tac v named) state in
      state, synchronise here ~context state, List.filter (fun w -> not (Kernel.alpha_equal v w)) renamable,
      List.map (fun w -> if Kernel.alpha_equal v w then named else w) fixed_by_method
  | None, None ->
  let ty = match supplied, inferred with
    | Some ty, _ -> ty
    | None, Some ty -> ty
    | None, None ->
        let fixed = List.filter (fun v -> List.exists (Kernel.alpha_equal v) (Proof_context.variables context)) fixed_by_method in
        reject Diagnostic.Proof_fix_type step.range (match fixed with
          | [] -> "give this fixed variable a type"
          | _ ->
              let names = String.concat " " (List.map spelling fixed) in
              Printf.sprintf "give this fixed variable a type: the goal has no parameter left to fix, and %s fixed %s; fix %s names %s"
                here.frame.introducer names names (if List.length fixed = 1 then "it" else "them")) in
  (match inferred with Some expected when not (Kernel.type_equal expected ty) ->
     reject Diagnostic.Proof_fix_type step.range "the fixed variable has a different type from the goal parameter" | _ -> ());
  (* The goal's parameter may share its name with a variable fixed
     outside the block, as one [arbitrary:] generalises does in every case
     of an induction, while the statement keeps it fixed with its facts. *)
  let variable = Kernel.make_variable (name, ty) in
  (match inferred with
   | Some _ when List.exists (fun v -> spelling v = name) (Proof_context.variables context) ->
       let fresh = spelling (Tactics.readable_variant (Proof_context.variables context) variable) in
       Refusal.refuse (Printf.sprintf "fixed variable %s already exists outside this block, and the goal's parameter %s is another \
                                 variable of that name, as one arbitrary: generalises in an induction's case is; fix %s names the parameter"
                   name name fresh)
   | _ -> ());
  state, Proof_context.fix context variable, renamable, fixed_by_method)
    (state, context, here.frame.renamable, here.frame.introduced) declarations in
  {(update here state context chain calculation) with renamable; introduced = fixed_by_method}

(* The names of the leading parameters of the goal. *)
let goal_parameters state = match Proof_state.goals state with
  | goal :: _ -> List.map spelling (fst (Syntax.strip_forall goal.Tactics.w))
  | [] -> []

(* A statement with neither [fixes] nor [assumes] quantifies its free
   variables in its goal rather than fixing them, which nothing else on
   the screen says: what to say of [names], the goal's parameters, where a
   step needed them fixed. *)
let quantified_in_goal names =
  let listed = String.concat " " names in
  Printf.sprintf "%s %s quantified in the goal, not fixed: a statement with neither fixes nor assumes \
                  quantifies its free variables in its goal; the line fixes %s in the statement fixes them for the whole proof, \
                  and fix %s here fixes them"
    listed (if List.length names = 1 then "is" else "are") listed listed

let check_assume ({checker = ({cancelled; on_occurrences; _} as checker); frame = {state; context; chain; calculation; theory; _}; abbreviations; claim_thesis; _} as here) (name, range) =
  let claim = Parser.parse_local_range ~abbreviations ?on_occurrences ~cancelled (Theory.syntax theory)
      ~scope:(Theory.scope theory) ~fixed:(Proof_context.variables context) ~assumptions:(Proof_context.hypotheses context) ?thesis:claim_thesis ~name range |> unwrap in
  refuse_misread theory [range] claim;
  (* An assumption generalises the variables it does not find fixed, and
     one naming only the goal's parameters, as a block of a statement with
     neither fixes nor assumes may, would assume them arbitrary, at a type
     of its own, rather than assume the goal's premise about them. *)
  let unfixed = List.map spelling claim.implicit_parameters in
  let bound = goal_parameters state in
  if unfixed <> [] && List.for_all (fun name -> List.mem name bound) unfixed then
    Refusal.refuse ("an assumption may only use parameters already fixed in this proof; "
              ^ quantified_in_goal (List.filter (fun name -> List.mem name unfixed) bound));
  let context, introduced = List.fold_left (fun (context, introduced) (name, p) ->
      let name = anonymous checker name in
      let context = Proof_context.assume context name (template claim p) in
      context, List.rev_append (Proof_context.current context) introduced) (context, []) claim.conclusions in
  update here state (Proof_context.set_current context (List.rev introduced)) chain calculation

let check_presume ({checker = ({cancelled; on_occurrences; _} as checker); frame = {context; calculation; theory; _}; step; abbreviations; claim_thesis; _} as here) (name, range) =
  let claim = Parser.parse_local_range ~abbreviations ?on_occurrences ~cancelled (Theory.syntax theory)
      ~scope:(Theory.scope theory) ~fixed:(Proof_context.variables context) ~assumptions:(Proof_context.hypotheses context) ?thesis:claim_thesis ~name range |> unwrap in
  refuse_misread theory [range] claim;
  let labels = List.map (fun (name, _) -> anonymous checker name) claim.conclusions in
  if List.length labels <> List.length (List.sort_uniq String.compare labels) then
    reject Diagnostic.Proof_duplicate_fact step.range "presumed facts must have distinct names";
  List.iter (fun name -> if Proof_context.locally_bound context name then
      reject Diagnostic.Proof_duplicate_fact step.range ("local fact " ^ name ^ " already exists")) labels;
  let proposition = Syntax.make_conjunctions (List.map (fun (_, p) -> template claim p) claim.conclusions) in
  let state = apply_in_context here ~defer:labels (fun goal ->
      let goal = {goal with Tactics.asl = List.map (fun (name, th) ->
          (if name = "this" then "" else name), th) goal.Tactics.asl} in
      let label theorem =
        let bindings = List.concat_map (fun (name, th) ->
            [Tactics.label_tac name th; Tactics.label_tac "this" th]) (labelled_conjuncts labels theorem) in
        Tactics.every (Tactics.assume_tac theorem :: List.rev bindings) in
      let goals, justify = Tactics.subgoal_then proposition label goal in
      match goals with
      | [deferred; main] -> [main; deferred], (function
          | [main; deferred] -> justify [deferred; main]
          | _ -> Internal_error.violated "a justification expecting two theorems received another number")
      | _ -> Internal_error.violated "a presumption's subgoal step produced other than two obligations") in
  update here state (synchronise here state) [] calculation

let check_apply ({checker = ({control; cancelled; on_occurrences; signature; validation; _} as checker); frame = ({state; context; chain; calculation; theory; _} as frame); proof_range; abbreviations; goal_free; _} as here) script =
  (* The method table says how a call names the branches it refines the
     goal into. A case analysis is split here rather than by the method,
     which would also introduce what [case] introduces. *)
  let refinement = Proof_method.refinement script in
  let case_refinement = match[@warning "-4"] refinement, script.Proof_script.node with
    | Proof_method.Case_analysis, Call (_, []) ->
        let supplied = if chain = [] then Proof_context.current_values context else chain in
        let value = match supplied with [value] -> value | _ -> Refusal.refuse "cases requires exactly one chained elimination fact" in
        let count, tactic = Proof_cases.continuation ~control value.theorem in
        let names = match Fact_value.case_names value with
          | Some names -> names
          | None -> List.init count (fun i -> "case" ^ string_of_int (i + 1)) in
        Some (ref names, tactic)
    | Proof_method.Case_analysis, Call (_, arguments) ->
        (* The branch names depend on the term, which is elaborated
           in the goal the split receives; they are read back once it
           has run. *)
        let names = ref [] in
        let fixed goal range =
          Parser.parse_term_range ~abbreviations ?on_occurrences ~cancelled (Theory.syntax theory)
            ~scope:(Theory.scope theory) ~fixed:goal.Tactics.ctx ~assumptions:(Tactics.goal_hypotheses goal) range |> unwrap in
        Some (names, fun goal ->
            let branches, refinement = Proof_induction.case_split ~control ~term:fixed theory arguments goal in
            names := branches;
            refinement)
    | _ -> None in
  (* An induction reports the principle it resolved against the very goal
     it refines, whose branches are named by its case metadata or read off
     it. A rule whose premises do not each conclude its predicates has no
     branches to read: its obligations stay unsplit and unnamed. *)
  let induction = ref None in
  let read_branches ~predicates (principle : Fact_value.t) =
    match[@warning "-4"] principle.cases with
    | Some (Fact_value.Induction metadata) when metadata.predicates = predicates -> Some metadata.branches
    | _ -> (try Some (Proof_cases.induction_cases ~predicates principle.theorem) with Refusal.Refused _ -> None) in
  let on_induction, coinduction = match refinement with
    | Proof_method.Induction ->
        Some (fun ~predicates principle ->
            induction := Option.map (fun branches -> predicates, principle, branches) (read_branches ~predicates principle)), None
    | Coinduction names -> None, Some (List.map Proof_case.ordinary names)
    | Case_analysis | Unnamed -> None, None in
  let values = Option.map (fun _ -> List.concat_map snd (Proof_context.values context)) on_induction in
  let before = List.length (Proof_state.goals state) in
  let state =
    if Proof_method.acts_on_every_goal script then
      (* Materialise the active lexical context only in its own
         obligation; sibling branches keep their own assumptions. *)
      let state = apply_in_context here Tactics.all_tac in
      method_ checker theory ~abbreviations ~chained:chain proof_range state script
    else apply_in_context here (fun goal ->
      let initial = Proof_state.start ~validation signature goal in
      let local = match case_refinement with
        | Some (_, tactic) -> Proof_state.apply tactic initial
        | None -> method_ checker theory ~abbreviations ?context:(view checker ~goal_free ~abbreviations:frame.abbreviations theory context chain calculation state)
                    ~chained:chain ?values ?on_induction proof_range initial script in
      let local = match !induction, Proof_state.goals local with
        | Some (predicates, principle, _), _ :: _ ->
            Proof_state.apply (Proof_cases.split_induction ~control ~predicates principle.theorem) local
        | _ -> local in
      Proof_state.refinement local) in
  let branch_names = match case_refinement with
    | Some (names, _) -> Some (List.map Proof_case.ordinary !names)
    | None ->
        match !induction with
        | Some (_, _, branches) -> Some branches
        | None -> coinduction in
  let state = match branch_names with
    | Some names ->
        if List.length names <> List.length (Proof_state.goals state) - before + 1 then
          Refusal.refuse "the induction rule's case metadata does not match its obligations";
        Proof_state.name_goals names state
    | None -> state in
  let frame = update here state (synchronise here state) [] calculation in
  let known = Proof_context.variables here.frame.context in
  let introduced = List.filter (fun v -> not (List.exists (Kernel.alpha_equal v) known)) (Proof_context.variables frame.context) in
  (* The names the goal's own quantifiers give, through its premises. *)
  let rec binders term = match Syntax.as_forall term with
    | Some (v, body) -> spelling v :: binders body
    | None -> (match Syntax.as_implication term with
        | Some (_, consequent) -> binders consequent
        | None -> []) in
  let written = match Proof_state.goals here.frame.state with goal :: _ -> binders goal.Tactics.w | [] -> [] in
  let frame = {frame with introduced; introducer = "the initial method";
                          renamable = List.filter (fun v -> not (List.mem (spelling v) written)) introduced} in
  if List.length (Proof_state.goals state) > before
  then {frame with base_theory = theory; base_context = frame.context; base_abbreviations = frame.abbreviations} else frame

let check_default ({frame = {state; chain; calculation; theory; _}; _} as here) =
  let before = List.length (Proof_state.goals state) in
  let state = apply_in_context here (default_rule (Fact_value.theorems chain)) in
  let frame = update here state (synchronise here state) [] calculation in
  if List.length (Proof_state.goals state) > before
  then {frame with base_theory = theory; base_context = frame.context; base_abbreviations = frame.abbreviations} else frame

let check_case ({checker = {control; _}; frame = ({state; base_theory; base_context; base_abbreviations; _} as frame); _} as here) (name, parameters) =
  let state = Proof_state.focus name state in
  let state = Proof_state.apply (Proof_cases.enter ~control ~parameters ~case:(Proof_state.case name state)) state in
  let context = synchronise here ~hidden:frame.case_labels ~context:base_context state in
  (* A case with no hypothesis between them fixes the variables the
     induction generalised along with the rule's parameters, where a case
     with one leaves them quantified: [fix] names them in either. *)
  let known = Proof_context.variables base_context in
  { (update here ~theory:base_theory state context [] Proof_calculation.empty) with
    abbreviations = base_abbreviations; case_labels = Proof_cases.labels name;
    introduced = List.filter (fun v -> not (List.exists (Kernel.alpha_equal v) known)) (Proof_context.variables context);
    introducer = "case " ^ name; renamable = [] }

let check_declare ({checker = {cancelled; on_occurrences; _}; frame = {state; context; chain; calculation; theory; _}; _} as here) range =
  let registered name = match Proof_context.find context (Ident.to_string name) with
    | Some _ -> None
    | None -> Option.map (fun (fact : Theory.fact) -> fact.name) (Theory.resolve_fact theory name) in
  let declaration = Parser.parse_command_range ?on_occurrences ~registered ~cancelled (Theory.syntax theory)
      ~scope:(Theory.scope theory) ~fixed:(Proof_context.variables context) range |> unwrap in
  (* No other command can appear inside a proof. *)
  let theory = match[@warning "-4"] declaration with
    | Command.Attributes {name; attributes} ->
        let theorems = match Proof_context.find context (Ident.to_string name) with
          | Some theorems -> theorems | None -> (Theory.fact theory name).theorems in
        let attributes = Theory.resolve_attributes theory attributes in
        fst (Theory.run theory (fun environment -> Environment.register environment attributes theorems))
    | Command.Include names -> Theory.include_bundles ~local:true theory names
    | Command.Notation _ -> fst (Theory.apply theory declaration)
    | _ -> Refusal.refuse "a proof-local declaration must register facts, notation or a bundle" in
  update here ~theory state context chain calculation

(* [...] is the right-hand side of the current fact, and a claim proved
   about the goal's parameters without fixing them has none: finishing it
   generalised them, so that it is an equation only under its quantifiers.
   The parser says only that [...] is missing, so its refusal is told why. *)
let ellipsis_note context state (diagnostic : Diagnostic.t) =
  match Proof_context.current context with
  | [theorem] when diagnostic.code = Diagnostic.Elaboration_unknown && Source.slice diagnostic.primary = "..." ->
      let generalised, body = Syntax.strip_forall (Kernel.conclusion theorem) in
      let names = List.map spelling generalised and bound = goal_parameters state in
      if names = [] || Option.is_none (Calculation_rules.endpoints body)
         || not (List.for_all (fun name -> List.mem name bound) names) then diagnostic
      else
        let note = Printf.sprintf "... is the right-hand side of the previous claim, which was generalised over %s \
                                   when it was proved; %s" (String.concat " " names) (quantified_in_goal names) in
        {diagnostic with details = Diagnostic.Explanation note :: diagnostic.details}
  | _ -> diagnostic

(* [...] is the last argument of the previous claim's relation. A relation
   written with notation may print another operand last, as [f′(x) = c]
   prints [c] though it is [has_derivative f c x], whose last argument is
   [x]; a step refused there is told which term [...] stood for. *)
let ellipsis_endpoint_note theory context range (diagnostic : Diagnostic.t) =
  match Proof_context.current context with
  | [theorem] when Text.contains (Source.slice range) "..." ->
      let claim = Kernel.conclusion theorem in
      (match Calculation_rules.endpoints claim, Syntax.strip_applications claim with
       | Some (_, last), (Kernel.Constant ({ name; _ }, _), _) when not (Syntax.is_equation claim) ->
           let shown = Printer.diagnostic_term_in {(Printer.options (Theory.syntax theory)) with fixed = Proof_context.variables context}
               (Theory.scope theory) in
           let written = shown claim and abbreviated = shown last in
           if String.ends_with ~suffix:abbreviated written then diagnostic
           else
             let note = Printf.sprintf "... is %s, the last argument of %s in the previous claim %s: a calculation \
                                        relates the last two arguments of a relation, whatever its notation prints last"
                 abbreviated name written in
             {diagnostic with details = Diagnostic.Explanation note :: diagnostic.details}
       | Some _, (Kernel.Constant _, _) | None, _
       | _, ((Kernel.Variable _ | Kernel.Application _ | Kernel.Abstraction _), _) -> diagnostic)
  | _ -> diagnostic

let check_bundle ({checker = {control; on_occurrences; _}; frame = {state; context; chain; calculation; theory; _}; step; _} as here) name declarations =
  let resolve name = Proof_context.find context (Ident.to_string name) in
  let theory = Bundle_check.define ~local:true ~fixed:(Proof_context.variables context) ~resolve ?on_occurrences ~control ~range:step.range theory name declarations |> unwrap in
  update here ~theory state context chain calculation

let check_let {checker; frame = ({context; theory; state; _} as frame); abbreviations; _} (name, range) =
  if List.mem name ["thesis"; "case"] then Refusal.refuse "the enclosing claim abbreviation cannot be rebound";
  let value = read_term checker theory context ~abbreviations range in
  if not (Kernel.free_variables_within (Proof_context.variables context) value) then (
    let fixed = Proof_context.variables context in
    let unfixed = List.filter (fun v -> not (Syntax.term_member v fixed)) (Kernel.free_variables value) in
    let base = "a term abbreviation may only use parameters already fixed in this proof" in
    let names = List.sort_uniq String.compare (List.map spelling unfixed) in
    let bound = goal_parameters state in
    if names <> [] && List.for_all (fun name -> List.mem name bound) names then
      Refusal.refuse (base ^ "; " ^ quantified_in_goal names)
    else Refusal.refuse base);
  if not (World.leq (Kernel.term_support value) (Proof_context.bound context)) then
    Refusal.refuse "the term abbreviation exceeds the enclosing grade allowance";
  {frame with abbreviations = (name, value) :: List.remove_assoc name frame.abbreviations}

let check_define ({checker; frame = {state; context; chain; calculation; theory; _}; abbreviations; _} as here) (name, range) =
  let value = read_term checker theory context ~abbreviations range in
  let v = Kernel.make_variable (name, Kernel.type_of value) in
  update here state (Proof_context.define context (name ^ "_def") v value) chain calculation

let check_moreover ({frame = {state; context; chain; calculation; _}; _} as here) finish =
  let accumulated = Proof_calculation.moreover ~command:(if finish then "ultimately" else "moreover")
      calculation (Proof_context.current context) in
  let context = if finish then Proof_context.set_current context (Proof_calculation.facts accumulated) else context in
  update here state context (if finish then List.map Fact_value.make (Proof_calculation.facts accumulated) else chain)
    (if finish then Proof_calculation.empty else accumulated)

let check_also ({checker = ({control; _} as checker); frame = {state; context; chain; calculation; theory; _}; abbreviations; _} as here) (finish, selection) =
  let explicit = Option.map (fun range -> Fact_value.theorems (read_facts checker theory context ~abbreviations range)) selection in
  let available = List.concat_map snd (Proof_context.facts context) in
  let bound = Proof_context.bound context in
  let dictionaries = Simp.dictionaries (Theory.fact_simplifier theory) in
  let accumulated = Proof_calculation.also ~control ~bound ~available ~dictionaries ?explicit
      (Theory.environment theory).calculation calculation (Proof_context.current context) in
  let context = if finish then Proof_context.set_current context (Proof_calculation.facts accumulated) else context in
  update here state context (if finish then List.map Fact_value.make (Proof_calculation.facts accumulated) else chain)
    (if finish then Proof_calculation.empty else accumulated)

(* The labels the open locale lends a proof that the declaration does not
   bind itself. A label the proof binds shadows each, as it would a theory's
   fact, while the declaration's own labels stay local: the proof may not
   bind them again in the same scope. *)
let lent theory own = List.filter (fun label -> not (List.mem label own)) (Theory.locale_labels theory)

(* A claim's [statement] is the text that opens its proof, over which its
   input state is observed, as in Isabelle; any other proof's input is
   observed where it starts. An [enclosed] proof ends where the proof
   enclosing it does, which records the final state there. *)
let rec complete ({capture; certificates; control; prelude; own; signature; validation; current_goals; unnamed; _} as checker) theory ?base ?(values = Theory.local_values theory) ?(goal_free = false) ?(abbreviations = []) ?introductions ?(chained_facts = []) ?(continuations = []) ?statement ?(enclosed = false) depth goal (proof : Proof_text.t) =
  if depth > 128 then exhausted proof.range "proof nesting exceeds 128 blocks";
  Search_control.poll control;
  match List.find_opt (fun (range, _) -> range.Source.source == proof.range.source
      && range.start = proof.range.start && range.stop = proof.range.stop) certificates with
  | Some (_, theorem) ->
      protect proof.range (fun () ->
          Proof_state.certify signature goal ~operation:"composed claim" theorem)
  | None ->
  let state = Proof_state.start ~validation signature goal in
  let introduction = match introductions with Some _ -> introductions | None when depth = 0 -> prelude | None -> None in
  let state = match introduction with
    | Some tactic -> protect proof.range (fun () -> Proof_state.apply tactic state)
    | None -> state in
  (* A nested proof enters a scope of its own, where it may shadow every
     label of the enclosing proof. *)
  let shadowable = if depth = 0 then lent theory own else [] in
  let context = protect proof.range (fun () ->
      Proof_context.create ~control ?base ~values ~shadowable signature (match Proof_state.goals state with g :: _ -> g | [] -> goal)) in
  let context = if depth = 0 then context else Proof_context.enter context in
  let bindings = abbreviations in
  let target = match Proof_state.goals state with first :: _ -> first.w | [] -> goal.w in
  let abbreviations = contextual_abbreviations ~goal_free context target bindings in
  let initial_frame = {state; context; goal_free; chain = []; calculation = Proof_calculation.empty;
    theory; base_theory = theory; base_context = context; abbreviations = bindings; base_abbreviations = bindings;
    case_labels = []; anonymous_serial = !unnamed; introduced = []; introducer = ""; renamable = []} in
  if capture && depth > 0 then raise (Captured (initial_frame, proof.range));
  record checker ~continuation:initial_frame
    ?context:(view checker ~goal_free ~abbreviations:bindings theory context [] Proof_calculation.empty state)
    proof.range (Option.value statement ~default:(Source.range proof.range.source proof.range.start proof.range.start)) Before false
    (if goal_free then [] else Proof_state.goals state);
  let final_context = ref None in
  (* Only a method command takes up the chained facts. *)
  let initial_commands commands = match[@warning "-4"] commands with
    | {Proof_text.node = Proof_text.Apply _ | Proof_text.Default; _} :: _ when chained_facts <> [] ->
        (* A recovered prefix receives the same initial facts and case
           metadata as the corresponding complete structured proof. *)
        {initial_frame with chain = chained_facts}
    | _ -> initial_frame in
  let state = match proof.node with
    | (Method _ | Using _) when goal_free -> reject Diagnostic.Proof_notepad proof.range "a notepad requires a forward proof block"
    | Method script ->
        (* An obtained thesis's continuation is a premise of the goal, as
           in Isabelle, which the method reads without its being chained. *)
        method_ checker theory ~abbreviations ~finish:true
          ?context:(view checker ~goal_free ~abbreviations:bindings theory context [] Proof_calculation.empty state)
          ~chained:chained_facts ~premises:continuations proof.range state script
    | Using (range, body) ->
        let ths = protect range (fun () -> chained_at theory context (read_facts checker theory context ~abbreviations range)) in
        (* Supplying facts replaces the current bundle while retaining older
           facts as logical assumptions for the enclosing reconstruction. *)
        let state = protect range (fun () ->
            let g = current range state in
            List.iter (fun value -> Tactics.admit "using" g value.Fact_value.theorem) ths;
            let state = Proof_state.apply (fun g ->
                [ {g with Tactics.asl = List.map (fun (name, th) ->
                      (if name = "this" then "" else name), th) g.Tactics.asl} ],
                Tactics.one_just) state in
            List.fold_right (fun value state -> Proof_state.apply (Tactics.label_tac "this" value.Fact_value.theorem) state) ths state) in
        let g = current range state in
        (* As in Isabelle, using adds its facts after those already chained. *)
        let chained_facts = chained_facts @ ths in
        (* Behind the facts supplied, the goal still has this context's
           facts, which the nested proof inherits rather than binds anew. *)
        let th = complete checker theory ~base:context ~values:(("this", ths) :: Proof_context.values context) ~abbreviations:bindings ~chained_facts ~continuations ~enclosed:true (depth + 1) g body in
        Proof_state.apply (Tactics.accept_as "proof" th) state
    | Block commands ->
        (* As in Isar, facts chained into proof (method) are the method's. *)
        let frame : frame = execute_many checker depth proof.range (initial_commands commands) commands in
        if goal_free then final_context := view checker ~goal_free ~abbreviations:frame.abbreviations
            frame.theory frame.context frame.chain frame.calculation frame.state;
        frame.state
    | Incomplete (commands, diagnostic) ->
        let frame : frame = execute_many checker depth proof.range (initial_commands commands) commands in
        snapshot checker ~goal_free proof.range diagnostic.primary Failed frame.state;
        raise (Rejected diagnostic) in
  let after () = record checker ?context:!final_context proof.range (Source.range proof.range.source proof.range.stop proof.range.stop)
      After false (if goal_free then [] else Proof_state.goals state) in
  if not enclosed then after ();
  let refused range message =
    if enclosed then after ();
    if !current_goals = [] then current_goals := [goal];
    reject Diagnostic.Proof_incomplete range message in
  let theorem = if goal_free then Logic.truth else match Proof_state.finish state with
    | Ok theorem -> theorem
    | Error Proof_state.Unsolved -> refused proof.range Proof_state.unsolved
    | Error (Proof_state.Unjustified {origin; reason}) ->
        (* A method may check what it was given, such as the context of an
           instantiated fact, only as it justifies its refinement: the
           refusal is reported at that refinement. *)
        refused (Option.value origin ~default:proof.range) reason in
  if not (goal_free || enclosed) then snapshot checker ~goal_free proof.range (Source.range proof.range.source proof.range.stop proof.range.stop) (Finalised (Kernel.grade theorem)) state;
  theorem

and execute_many checker depth proof_range frame commands =
  List.fold_left (execute checker depth proof_range) frame commands

and execute checker depth proof_range ({state; context; chain; calculation; theory; _} as frame) (step : Proof_text.step) =
  let {steps; max_steps; control; unnamed; _} = checker in
  incr steps;
  if !steps > max_steps then exhausted step.range "structured proof step limit exceeded";
  Search_control.step control;
  let goal_free = frame.goal_free in
  (* Only these commands need a goal, chained or not. *)
  let rec command : Proof_text.command -> Proof_text.command = function[@warning "-4"]
    | Chained chained -> command chained
    | other -> other in
  (match[@warning "-4"] command step.node with
   | Show _ | Apply _ | Presume _ | Next | Case _ when goal_free ->
       reject Diagnostic.Proof_notepad step.range "a notepad has no goal; use have to prove a local claim"
   | _ -> ());
  let target = match Proof_state.goals state with g :: _ -> g.w | [] -> Syntax.truth_term in
  let thesis = Proof_refine.conclusion context target in
  let claim_thesis = if goal_free || Proof_state.goals state = [] then None else Some thesis in
  let abbreviations = contextual_abbreviations ~goal_free:(goal_free || Proof_state.goals state = []) context target frame.abbreviations in
  record checker ~continuation:frame ?context:(view checker ~goal_free ~abbreviations:frame.abbreviations theory context chain calculation state) proof_range step.range Before false (display ~goal_free context state);
  let here = {checker; depth; proof_range; frame; step; abbreviations; target; claim_thesis; goal_free} in
  let result : frame = protect step.range (fun () -> check_command here) in
  let result = {result with anonymous_serial = !unnamed; abbreviations = List.filter (fun (_, value) ->
      Kernel.free_variables_within (Proof_context.variables result.context) value) result.abbreviations} in
  let {state; context; chain; calculation; _} = result in
  record checker ~continuation:result ?context:(view checker ~goal_free ~abbreviations:result.abbreviations result.theory context chain calculation state) proof_range step.range After false (display ~goal_free context state);
  result

and check_command ({checker; frame = {context; chain; calculation; state; base_theory; base_context; base_abbreviations; _} as frame; step; goal_free; abbreviations; _} as here) =
  let {control; _} = checker in
  let theory = frame.theory in
  match step.node with
  (* One step: the chained command is checked here, not executed again, so
     that it is counted, charged and observed once. *)
  | Chained command ->
      check_command {here with frame = {frame with chain = Proof_context.current_values context}; step = {step with node = command}}
  | Fix declarations -> check_fix here declarations
  | Assume (name, range) -> check_assume here (name, range)
  | Presume (name, range) -> check_presume here (name, range)
  | Have (name, range, proof) -> check_have here (name, range, proof)
  | Show (range, proof) -> check_show here (range, proof)
  | Apply script -> check_apply here script
  | Default when goal_free -> frame
  | Default -> check_default here
  | Case (name, parameters) -> check_case here (name, parameters)
  | Declare range -> check_declare here range
  | Bundle {name; declarations} -> check_bundle here name declarations
  | Note ("", range) -> update here state (Proof_context.set_current_values ~control context (read_facts checker theory context ~abbreviations range)) chain calculation
  | Note (name, range) -> update here state (Proof_context.note_values ~control context name (read_facts checker theory context ~abbreviations range)) chain calculation
  | From range ->
      let ths = chained_at theory context (read_facts checker theory context ~abbreviations range) in
      update here state (Proof_context.set_current_values ~control context ths) ths calculation
  | Then_facts -> update here state context (Proof_context.current_values context) calculation
  | With range ->
      let ths = chained_at theory context (read_facts checker theory context ~abbreviations range) @ Proof_context.current_values context in
      update here state (Proof_context.set_current_values ~control context ths) ths calculation
  | Let (name, range) -> check_let here (name, range)
  | Define (name, range) -> check_define here (name, range)
  | Obtain (declarations, label, range, proof) -> check_obtain here (declarations, label, range, proof)
  | Consider (alternatives, proof) -> check_consider here (alternatives, proof)
  | Scope commands -> check_scope here commands
  | Next -> { (update here ~theory:base_theory state (synchronise here ~hidden:frame.case_labels ~context:base_context state) [] Proof_calculation.empty) with
              abbreviations = base_abbreviations; case_labels = [] }
  | Moreover finish -> check_moreover here finish
  | Also (finish, selection) -> check_also here (finish, selection)

and prove_claim ({checker = ({cancelled; on_occurrences; _} as checker); frame = ({context; chain; theory; state; _} as frame); depth; abbreviations; claim_thesis; _} as here) name range proof =
  let claim = match Parser.parse_local_range ~abbreviations ?on_occurrences ~cancelled (Theory.syntax theory)
      ~scope:(Theory.scope theory) ~fixed:(Proof_context.variables context) ~assumptions:(Proof_context.hypotheses context) ?thesis:claim_thesis ~name range with
    | Ok claim -> claim
    | Error diagnostic -> raise (Rejected (ellipsis_note context state diagnostic)) in
  refuse_misread theory [range] claim;
  (* A whole conclusion that is a variable the claim generalises, and that
     none of its premises mentions, claims every proposition. Written as a
     name for falsity, such as False, it is almost certainly meant as ⊥. A
     variable named after for is meant, as is one a premise mentions, as
     the thesis of an elimination is. *)
  List.iter (fun (_, conclusion) ->
      if List.exists (Kernel.alpha_equal conclusion) claim.implicit_parameters
         && not (List.exists (fun (_, premise) -> Kernel.is_free_in conclusion premise) claim.premises) then
        Proof_trace.warn ~at:(Trace_location.of_range ~theory:(Theory.name theory) range) Proof_trace.Variable_conclusion
          (Printf.sprintf "%s is read as a proposition variable, which this claim generalises, so the claim is that %s; \
                           falsity is written %s, and a proposition variable that is meant is named after %s"
             (Syntax_error.quoted (fst (Syntax.destruct_variable conclusion)))
             (if claim.premises = [] then "every proposition holds" else "its premises imply every proposition")
             (Syntax_error.quoted "⊥") (Syntax_error.quoted "for")))
    claim.conclusions;
  let labels = List.map (fun (label, _) -> anonymous checker label) claim.conclusions in
  let proposition = template claim (Syntax.make_conjunctions (List.map snd claim.conclusions)) in
  (* Implicit parameters belong to this claim too. Fix them before its
     proof reads term arguments: otherwise a fact specialised at [x]
     mentions a new free variable while its goal still quantifies [x].
     Explicit quantifiers inside the conclusion are not parameters here
     and keep their written scopes. *)
  let introduced = all_parameters claim in
  (* As in Isar, a claim's own premises are [that]; an enclosing claim's
     are no longer called so. *)
  let shadow = if claim.premises = [] || not (List.mem_assoc "that" (Proof_context.facts context)) then Tactics.all_tac else fun (g : Tactics.goal) ->
      [{g with asl = List.map (fun (name, th) -> (if name = "that" then "" else name), th) g.asl}], Tactics.one_just in
  let introductions = List.fold_left (fun tactic v -> Tactics.then_ tactic (Tactics.x_gen_tac v)) shadow introduced in
  let introductions = List.fold_left (fun tactic (name, _) ->
      Tactics.then_ tactic (Tactics.disch_then (fun th ->
          Tactics.every (Tactics.label_tac "that" th :: if name = "" then [] else [Tactics.label_tac name th])))) introductions claim.premises in
  (* Labels prepend, so the bundle is put back in source order. *)
  let introductions = if claim.premises = [] then introductions else Tactics.then_ introductions (fun (g : Tactics.goal) ->
      let premises, others = List.partition (fun (name, _) -> name = "that") g.asl in
      [{g with asl = List.rev premises @ others}], Tactics.one_just) in
  let theorem =
    try complete checker theory ~base:context ~values:(("this", Proof_context.current_values context) :: Proof_context.values context) ~abbreviations:frame.abbreviations ~introductions ~chained_facts:chain ~statement:(statement here proof) (depth + 1) (local_goal here proposition) proof
    with Rejected diagnostic ->
      let diagnostic = ellipsis_endpoint_note theory context range diagnostic in
      if claim.open_types = [] then raise (Rejected diagnostic);
      let claim = {claim with open_types = own_open_types ~chained:(Fact_value.theorems chain) theory context claim} in
      raise (Rejected (if claim.open_types = [] then diagnostic else Proof_report.open_types theory claim diagnostic)) in
  let theorem = List.fold_left (fun th fact ->
      if List.exists (Kernel.alpha_equal (Kernel.conclusion fact)) (Kernel.hypotheses th)
      then Conversion.cut_hypothesis fact th else th) theorem (Fact_value.theorems chain) in
  let local = Logic.specialise_list (all_parameters claim) theorem in
  let variables = Proof_context.variables context @ all_parameters claim in
  let assume = Kernel.assume ~context:(Kernel.Context.of_terms variables) in
  let local = List.fold_left (fun th (_, p) -> Logic.modus_ponens th (assume p)) local claim.premises in
  theorem, labelled_conjuncts labels local |> List.map (fun (label, th) ->
      label, Logic.generalise_list (all_parameters claim) (List.fold_right (fun (_, p) th -> Logic.discharge p th) claim.premises th))

and check_have ({frame = {state; context; calculation; _}; step; _} as here) (name, range, proof) =
  if name <> "" && Proof_context.locally_bound context name then
    reject Diagnostic.Proof_duplicate_fact step.range ("local fact " ^ name ^ " already exists");
  let _, facts = prove_claim here name range proof in
  let context = List.fold_left (fun context (name, th) -> Proof_context.note context name [th]) context facts in
  update here state (Proof_context.set_current context (List.map snd facts)) [] calculation

and check_show ({checker = {control; _}; frame = {state; context; calculation; theory; _}; _} as here) (range, proof) =
  if Proof_state.goals state = [] then
    Refusal.refuse "there is nothing left to show: every obligation has been discharged";
  let theorem, _ = prove_claim here "" range proof in
  let unused = List.filter (fun v -> not (Kernel.is_free_in v (Kernel.conclusion theorem))) (Proof_context.parameters context) in
  let theorem = Proof_context.export ~control context (Proof_context.root context) theorem in
  let dictionaries = Simp.dictionaries (Theory.fact_simplifier theory) in
  let unmatched = "the exported result does not match any available obligation" in
  let state = try Proof_state.refine_unique ~origin:here.step.range (Proof_refine.refinements ~dictionaries ~control theorem) state with
    | (Proof_state.Unmatched | Refusal.Refused _) as failure when unused <> [] ->
      (* An exported result quantifies every fixed parameter, including
         one the claim never mentions, which the goal cannot match. *)
      let message = match failure with Refusal.Refused {reason = message; _} -> message | _ -> unmatched in
      Refusal.refuse (Printf.sprintf "%s: the result is generalised over %s, which the claim does not use; fix only variables the goal quantifies"
                  message (String.concat ", " (List.map (fun v -> fst (Syntax.destruct_variable v)) unused)))
    | Proof_state.Unmatched ->
      (* What was shown beside what was open, and, where the two display
         alike, where they part. *)
      match Proof_state.goals state with
      | [] -> Refusal.refuse unmatched
      | goal :: _ ->
          let shown term = Printer.diagnostic_term_in {(Printer.options (Theory.syntax theory)) with fixed = goal.ctx}
              (Theory.scope theory) term in
          let result = shown (Kernel.conclusion theorem) and open_ = shown goal.w in
          let parts = if result <> open_ then "" else
              match Proof_report.distinction theory dictionaries ~fixed:goal.ctx (Kernel.conclusion theorem) goal.w with
              | Some parts -> ", which displays alike but differs in " ^ parts
              | None -> "" in
          Refusal.refuse (Printf.sprintf "%s: it shows %s, and the first open obligation is %s%s" unmatched result open_ parts) in
  update here state (synchronise here state) [] calculation

and check_obtain ({checker = ({cancelled; _} as checker); frame = ({state; context; chain; calculation; theory; _} as frame); depth; abbreviations; target; _} as here) (declarations, label, range, proof) =
  (* Clauses split at and, each with its own label, as in have. *)
  let clauses = match Proof_statement.parse ~cancelled ~name:label range |> unwrap with
    | {conclusions; assumptions = []; parameters = []} -> conclusions
    | _ -> Refusal.refuse "obtain states its conditions with where and and, not with if or for" in
  let context, variables, propositions = claim_parameters checker theory context ~abbreviations ~target ~chained:(Fact_value.theorems chain) declarations (List.map snd clauses) in
  let existence = List.fold_right (fun v body -> Syntax.make_exists (v, body)) variables (Syntax.make_conjunctions propositions) in
  (* As in Isar, the proof establishes an arbitrary thesis from the
     rule that the conditions yield it for every choice of the
     witnesses: [∀thesis. (∀xs. p₁ ⇒ … ⇒ pₙ ⇒ thesis) ⇒ thesis], which
     an [obtains] lemma states and so closes by [rule]. Taking the
     existential claim for thesis recovers the witnesses. *)
  let used = Proof_context.variables context @ variables @ List.concat_map Kernel.free_variables propositions in
  let thesis = Kernel.variant used (Kernel.make_variable ("thesis", Kernel.prop_type)) in
  let clause = Syntax.make_iterated_forall (variables,
      List.fold_right (fun p body -> Syntax.make_implication (p, body)) propositions thesis) in
  let obligation = Syntax.make_forall (thesis, Syntax.make_implication (clause, thesis)) in
  (* As in Isabelle, the proof shows the thesis with the clause as
     an unnamed premise, which a rule concluding an arbitrary thesis
     meets at the thesis itself and a terminal proof then closes by
     assumption. It is left unnamed so that [that] still names the
     enclosing claim's premises. *)
  let introductions = Tactics.then_ (Tactics.x_gen_tac thesis) (Tactics.disch_then (Tactics.label_tac "")) in
  let th =
    let continuation = complete checker theory ~base:context ~values:(("this", Proof_context.current_values context) :: Proof_context.values context) ~abbreviations:frame.abbreviations ~introductions ~chained_facts:chain ~continuations:[clause] ~statement:(statement here proof) (depth + 1) (local_goal here ~context obligation) proof in
    let scope = Proof_context.variables context @ variables in
    let conditions = List.map (Kernel.assume ~context:(Kernel.Context.of_terms scope)) propositions in
    let witnessed = Logic.exists_chain existence variables (Logic.list_conj conditions) in
    let rule = Logic.generalise_list variables (List.fold_right Logic.discharge propositions witnessed) in
    Logic.modus_ponens (Logic.specialise existence continuation) rule in
  let context = match clauses with
    | [(label, _)] -> Proof_context.obtain_many context variables (anonymous checker label) th
    | _ ->
        let names = List.map (fun (label, _) -> anonymous checker label) clauses in
        if List.length names <> List.length (List.sort_uniq String.compare names) then
          Refusal.refuse "obtained facts must have distinct names";
        let context = Proof_context.obtain_many context variables (anonymous checker "") th in
        let current_fact = match Proof_context.current context with
          | fact :: _ -> fact
          | [] -> Internal_error.violated "an obtained fact is not the current fact" in
        let parts = Logic.conj_parts (List.length clauses) current_fact in
        let context = List.fold_left2 (fun context name part -> Proof_context.note context name [part]) context names parts in
        Proof_context.set_current context parts in
  update here state context [] calculation

and check_consider ({checker = ({cancelled; _} as checker); frame = ({state; context; chain; calculation; theory; _} as frame); depth; abbreviations; target; _} as here) (alternatives, proof) =
  let syntax = Theory.syntax theory and scope = Theory.scope theory in
  let alternatives = Proof_text.alternatives ~cancelled ~symbols:(Parser.symbols syntax ~scope)
      ~complete:(Parser.reads_as_term ~cancelled syntax ~scope)
      ~elaborates:(fun range -> Result.is_ok (Parser.parse_prop_range ~abbreviations ~cancelled syntax ~scope
                                                 ~fixed:(Proof_context.variables context) ~assumptions:(Proof_context.hypotheses context) range))
      alternatives |> unwrap in
  let names = List.map (fun (alternative : Proof_text.alternative) -> alternative.name) alternatives in
  if List.length names <> List.length (List.sort_uniq String.compare names) then Refusal.refuse "consider case names must be distinct";
  let context, branches = List.fold_left_map (fun context (alternative : Proof_text.alternative) ->
      let context, variables, propositions = claim_parameters checker theory context ~abbreviations ~target ~chained:(Fact_value.theorems chain) alternative.parameters [alternative.proposition] in
      let proposition = match propositions with
        | proposition :: _ -> proposition
        | [] -> Internal_error.violated "an alternative states no proposition" in
      context, (variables, proposition)) context alternatives in
  let used = Proof_context.variables context @ List.concat_map (fun (vs, p) -> vs @ Kernel.free_variables p) branches in
  let result = Kernel.variant used (Kernel.make_variable ("thesis", Kernel.prop_type)) in
  let clauses = List.map (fun (variables, premise) ->
      Syntax.make_iterated_forall (variables, Syntax.make_implication (premise, result))) branches in
  let obligation = Syntax.make_forall (result, List.fold_right (fun p q -> Syntax.make_implication (p, q)) clauses result) in
  let th = complete checker theory ~base:context ~values:(("this", Proof_context.current_values context) :: Proof_context.values context) ~abbreviations:frame.abbreviations ~chained_facts:chain ~statement:(statement here proof) (depth + 1) (local_goal here ~context obligation) proof in
  let value = Fact_value.name_continuation names (Fact_value.make th) in
  update here state (Proof_context.note_values context (anonymous checker "") [value]) [] calculation

and check_scope ({checker = ({control; _} as checker); frame = ({state; context; calculation; theory; _} as frame); depth; proof_range; _} as here) commands =
  (* Every other command is forward reasoning. *)
  let rec forward (step : Proof_text.step) = match[@warning "-4"] step.node with
    | Show _ | Apply _ | Default | Presume _ | Next | Case _ -> false
    | Chained command -> forward {step with node = command}
    | Scope commands -> List.for_all forward commands
    | _ -> true in
  if not (List.for_all forward commands) then
    Refusal.refuse "an anonymous forward block exports facts; use have for a local goal";
  let inner = Proof_context.detach context in
  let inner = (execute_many checker (depth + 1) proof_range {frame with context = inner; chain = []; calculation = Proof_calculation.empty; base_theory = theory; base_context = inner; base_abbreviations = frame.abbreviations} commands).context in
  let ths = List.map (Fact_value.map (Proof_context.export ~control inner context)) (Proof_context.current_values inner) in
  update here state (Proof_context.set_current_values context ths) [] calculation

(* The proof hands each step's fragments to the parser, so grouping
   parentheses within its text are removable only where the proof, read
   again without them, has the same steps: a fragment runs to the next
   step, and a pair may be what keeps a proof-step word within it. *)
let delimiting (proof : Proof_text.t) cancelled = Option.map (fun report occurrences ->
    report (List.map (fun (occurrence : Parser.occurrence) -> match occurrence.kind with
        | Parentheses find ->
            let delimited ~outer ~removed = outer ~removed && Proof_text.same_steps ~cancelled proof ~blanked:removed in
            {occurrence with kind = Parentheses (fun ~delimited:outer ~budget -> find ~delimited:(delimited ~outer) ~budget)}
        | Variable _ | Constant _ | Type_constructor _ | Type_alias _ | Type_variable _ | Notation _ | Fact _
        | Application _ | Lambda _ | Notated _ | Qualified _ -> occurrence) occurrences))

let run (type outcome) ~notepad ?(observe = true) ?(capture = false) ?(certificates = []) ?(max_steps = 10_000) ?extensions ?control ?prelude ?(own = []) ?on_failure ?on_occurrences ?on_alternatives (mode : outcome mode) theory original proof =
  Callback_guard.protect_option on_occurrences (fun on_occurrences : (outcome, Diagnostic.t) Stdlib.result ->
  if max_steps < 1 then invalid_arg "structured proof step limit must be positive";
  let control = Search_control.resolve control in
  let on_occurrences = delimiting proof (fun () -> Search_control.poll control; false) on_occurrences in
  let signature = Theory.signature theory in
  let checker = {
    observe; capture; certificates; max_steps; extensions; control; prelude; own; on_occurrences; on_alternatives; signature;
    cancelled = (fun () -> Search_control.poll control; false);
    validation = Proof_state.validation signature;
    steps = ref 0; snapshots = ref []; snapshot_count = ref 0; omitted_snapshots = ref 0;
    current_goals = ref [original];
    unnamed = ref (match mode with Whole -> 0 | Resumed frame -> frame.anonymous_serial);
  } in
  let failure diagnostic =
    Option.iter (fun report -> report (List.rev !(checker.snapshots))) on_failure;
    Error (Proof_report.attach theory !(checker.current_goals) diagnostic) in
  try
    match mode with
    | Resumed frame ->
        (* Only a command block can be resumed. *)
        let commands = match[@warning "-4"] proof.Proof_text.node with
          | Proof_text.Block commands -> commands
          | _ -> reject Diagnostic.Proof_resume proof.range "continuation expects a complete command block" in
        let frame : frame = execute_many checker 0 proof.range frame commands in
        Ok (frame, List.rev !(checker.snapshots))
    | Whole ->
        let theorem = complete checker theory ~goal_free:notepad 0 original proof in
        Ok {theorem; snapshots = List.rev !(checker.snapshots); source_checked = true}
  with
  | Rejected diagnostic -> failure diagnostic
  | Search_control.Resource_limit {message; _} -> failure
      (Diagnostic.exhaustion ~code:Diagnostic.Proof_resource ~phase:Diagnostic.Proof proof.range message)
  (* Every step reports its own failures at its own range; this only locates
     a failure no step claimed, so that it still reaches the author as a
     diagnostic on the proof rather than escaping the checker. A fault of the
     checker, such as {!Internal_error.Violated}, is not the author's: it
     propagates to the entry point, which reports an internal error. *)
  | Refusal.Refused {reason = message; _} -> failure
      (Diagnostic.error ~code:Diagnostic.Proof_structured ~phase:Diagnostic.Proof proof.range message))


(* Each domain's seconds in outermost proofs, and how deeply it is proving
   now, so that a proof run inside another counts once. *)
let proving = Domain.DLS.new_key (fun () -> (ref 0., ref 0))

let proof_seconds () = !(fst (Domain.DLS.get proving))

let prove ?observe ?max_steps ?extensions ?control ?prelude ?own ?on_failure ?on_occurrences ?on_alternatives theory original proof =
  let seconds, depth = Domain.DLS.get proving in
  let started = if !depth = 0 then Unix.gettimeofday () else 0. in
  let finally () =
      decr depth;
      if !depth = 0 then seconds := !seconds +. (Unix.gettimeofday () -. started) in
  let action () =
    incr depth;
    run ~notepad:false ?observe ?max_steps ?extensions ?control ?prelude ?own ?on_failure ?on_occurrences ?on_alternatives
      Whole theory original proof in
  match action () with
  | result -> finally (); result
  | exception error -> finally (); raise error

let notepad ?max_steps ?extensions ?control ?on_failure ?on_occurrences theory ~variables ~facts proof =
  let goal = Tactics.{ctx = variables; asl = facts; ambient = []; w = Syntax.truth_term; bound = Theory.allowance} in
  (* The internal frame supplies scope and grade to forward commands. Its truth
     placeholder is neither displayed nor published as a notepad result. *)
  Result.map (fun (result : result) -> result.snapshots)
    (run ~notepad:true ?max_steps ?extensions ?control ?on_failure ?on_occurrences Whole theory goal proof)

let start ?control ?prelude ?(own = []) theory goal =
  let signature = Theory.signature theory in
  let state = Proof_state.start signature goal in
  let state = match prelude with None -> state | Some tactic -> Proof_state.apply tactic state in
  let focused = match Proof_state.goals state with first :: _ -> first | [] -> goal in
  let context = Proof_context.create ?control ~values:(Theory.local_values theory)
      ~shadowable:(lent theory own) signature focused in
  {state; context; goal_free = false; chain = []; calculation = Proof_calculation.empty;
   theory; base_theory = theory; base_context = context; abbreviations = []; base_abbreviations = []; case_labels = []; anonymous_serial = 0;
   introduced = []; introducer = ""; renamable = []}

let advance ?max_steps ?extensions ?control ?on_occurrences (frame : continuation) proof =
  let control = Search_control.resolve control in
  let original = Proof_context.goal (Proof_context.root frame.context) Syntax.truth_term in
  Search_control.reconstruct control (fun () ->
      run ~notepad:frame.goal_free ?max_steps ?extensions ~control ?on_occurrences (Resumed frame) frame.theory original proof)

let pending (frame : continuation) = Proof_state.goals frame.state
let language (frame : continuation) = frame.theory
let finish ?control (frame : continuation) =
  if frame.goal_free then Refusal.refuse "a forward context has no theorem";
  let control = Search_control.resolve control in
  Search_control.reconstruct control (fun () -> Proof_state.theorem frame.state)

let observe (frame : continuation) =
  context_view ~goal_free:frame.goal_free ~abbreviations:frame.abbreviations frame.theory
    frame.context frame.chain frame.calculation frame.state,
  display ~goal_free:frame.goal_free frame.context frame.state

let fork ?control ?on_occurrences (parent : continuation) command =
  let control = Search_control.resolve control in
  let placeholder = Proof_context.goal (Proof_context.root parent.context) Syntax.truth_term in
  try
    match Search_control.reconstruct control (fun () ->
        run ~notepad:parent.goal_free ~capture:true ~control ?on_occurrences (Resumed parent) parent.theory placeholder command) with
    | Error diagnostic -> Error diagnostic
    | Ok _ -> Error (Diagnostic.error ~code:Diagnostic.Research_no_claim ~phase:Diagnostic.Proof command.range
        "a local proposal must contain one claim with a proof: have, show, obtain or consider")
  with Captured (child, hole) -> Ok {parent; command; hole; child}

let claim_continuation claim = claim.child

let join ?control ?parent claim theorem =
  let control = Search_control.resolve control in
  let parent = Option.value ~default:claim.parent parent in
  let placeholder = Proof_context.goal (Proof_context.root parent.context) Syntax.truth_term in
  Search_control.reconstruct control (fun () ->
      Result.map fst (run ~notepad:parent.goal_free ~certificates:[claim.hole, theorem] ~control (Resumed parent)
           parent.theory placeholder claim.command))
