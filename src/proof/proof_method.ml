[@@@warning "+4"]

(** Methods return ordinary untrusted tactics; the proof state owns validation. *)
open Tactics

exception Extension_error of string
(** An isolated extension crashed or returned an invalid result. Unlike normal
    tactic failure, this aborts alternatives and is reported at the method call. *)

type argument = Term of Kernel.term | Facts of Kernel.thm list

type extension = Ident.t * (argument list -> Tactics.tactic)

exception Elaboration of Diagnostic.t

(* A method's failure, with the goals it failed at. The report on those
   goals is rendered only for a failure that escapes the script: most are
   recovered by [|], [try] or [repeat] and never shown. *)
exception Method_failure of Diagnostic.t * Tactics.goal list

exception Resource_limit of Diagnostic.t * Tactics.goal list

let error code range message = Diagnostic.error ~code ~phase:Diagnostic.Proof range message
let exhausted range message = Diagnostic.exhaustion ~code:Diagnostic.Proof_resource ~phase:Diagnostic.Proof range message

(* An unqualified section offers its facts to the method's default buckets,
   and keeps whichever fit: [add: f] asks for [f] to be used, not for it to be
   used one particular way. A method that simplifies has the rewrites as well, which
   is what an unqualified fact argument always meant to it. *)
let searching = [Attribute.Intro; Attribute.Elim]

let simplifying = Attribute.Simp :: searching

let words text =
  String.split_on_char ' ' (String.map (function '\t' | '\n' | '\r' -> ' ' | c -> c) text)
  |> List.filter (fun word -> word <> "")

(** The words a rule section may begin with, for editor completion and
    highlighting. A section is [selector? polarity? :], so these are the
    spellings that may stand before the colon. *)
let sections = ["simp"; "cong"; "split"; "intro"; "elim"; "dest"; "sep"; "wp"; "spec"; "add"; "del"; "only"; "flip"]

type observation = { range : Source.range; before : Tactics.goal; after : Tactics.goal list option }

let refuse name condition = Refusal.refuse (name ^ ": " ^ condition)

let within_grade name (goal : Tactics.goal) grade =
  if not (World.leq grade goal.bound) then
    Refusal.refuse_as Grade_exceeded
      (Printf.sprintf "%s: grade %s exceeds the goal's grade %s" name
         (World_name.name grade) (World_name.name goal.bound))

(* The basic methods say what they need of the goal before asking a tactic
   for it, so that a goal of the wrong shape is reported in the method's own
   terms rather than in those of whichever destructor the tactic uses. *)
let introduce ~guarded (goal : Tactics.goal) =
  if not (Syntax.is_forall goal.w || Syntax.is_implication goal.w || Syntax.is_negation goal.w) then
    refuse "intro" "the goal has no parameter or premise to introduce";
  repeat (guarded (gen_tac <|> disch_tac)) goal

let extensionality (goal : Tactics.goal) =
  match Syntax.as_equation goal.w with
  | Some (left, _) when Option.is_some (Syntax.as_function_type (Kernel.type_of left)) -> fun_ext_tac goal
  | _ -> refuse "ext" "the goal is not an equation between functions"

let uniqueness (goal : Tactics.goal) =
  if not (Syntax.is_unique_exists goal.w) then refuse "unique" "the goal is not a unique existence claim";
  unique_tac goal

(* The laws of the quotient a projection maps into, found under the type's
   name exactly as [induct] finds a type's principle, and admitted at the
   goal's grade before anything is built from them. *)
let quotient_laws theory (goal : Tactics.goal) projection =
  (* Any other type has no quotient laws. *)
  match[@warning "-4"] Syntax.destruct_function_type (Kernel.type_of projection) with
  | _, Kernel.Type_application ({name; _}, _, _) ->
      let law suffix =
        let fact = Ident.of_string (name ^ "." ^ suffix) in
        match Theory.find_fact theory fact with
        | Some {theorems = [theorem]; _} -> Some theorem
        | _ -> (
            (* The type is a quotient whose laws are hidden, not no quotient. *)
            match Theory.hidden_note theory fact with
            | "" -> None
            | note -> Refusal.refuse ("quotient: the law " ^ Ident.to_string fact ^ " is not visible" ^ note)) in
      (match law "eq_iff", law "represented" with
       | Some eq_iff, Some represented ->
           Tactics.admit "quotient" goal eq_iff;
           Tactics.admit "quotient" goal represented;
           Some {Quotient.eq_iff; represented}
       | _ -> None)
  | _ | exception Refusal.Refused _ -> None

let lift_through_quotients theory (goal : Tactics.goal) =
  if not (Syntax.is_unique_exists goal.w) then refuse "quotient" "the goal is not a unique existence claim";
  let avoid = goal.ctx @ List.concat_map (fun (_, th) -> Kernel.free_variables (Kernel.conclusion th)) goal.asl in
  let obligation, justify = Quotient.respectful ~avoid (quotient_laws theory goal) goal.w in
  ([{goal with w = obligation}], fun proofs -> justify (one_just proofs))

let witness value (goal : Tactics.goal) =
  if not (Syntax.is_exists goal.w) then refuse "witness" "the goal is not an existential claim";
  if not (List.for_all (fun v -> List.exists (Kernel.alpha_equal v) goal.ctx) (Kernel.free_variables value)) then
    refuse "witness" "the witness uses variables outside the goal's context";
  within_grade "witness" goal (Kernel.term_support value);
  (* A witness that is an abstraction applied in the body leaves a redex
     wherever the body applies the bound variable, and the methods that
     follow, blast and iprover among them, would search through it. *)
  match value with
  | Kernel.Abstraction _ -> then_ (exists_tac value) beta_tac goal
  | Kernel.Variable _ | Kernel.Constant _ | Kernel.Application _ -> exists_tac value goal

let split (goal : Tactics.goal) =
  if Syntax.is_conjunction goal.w then conj_tac goal
  else match Syntax.as_equation goal.w with
    | Some (left, _) when Kernel.type_equal (Kernel.type_of left) Kernel.prop_type -> eq_tac goal
    | _ -> refuse "split" "the goal is neither a conjunction nor an equivalence"

let disjunct name tactic (goal : Tactics.goal) =
  if not (Syntax.is_disjunction goal.w) then refuse name "the goal is not a disjunction";
  tactic goal

let exact name theorem (goal : Tactics.goal) =
  Tactics.admit name goal theorem;
  if not (Matching.eta_equal (Kernel.conclusion theorem) goal.w) then refuse name "the theorem does not prove the goal";
  Tactics.accept_as name theorem goal

let truth (goal : Tactics.goal) =
  if not (Kernel.alpha_equal goal.w Syntax.truth_term) then refuse "truth" "the goal is not ⊤";
  Tactics.accept_as "truth" Logic.truth goal

(* A script's alternatives: what a failed [a | b] reports of each of them,
   without the goal each was tried at, which is the goal of them all. *)
let alternative (diagnostic : Diagnostic.t) = {diagnostic with details = []; causes = []}

let alternatives (diagnostic : Diagnostic.t) = diagnostic.causes @ [alternative diagnostic]

(* What a citation may explain of a call that fails: a clause for its
   message, with an edit to the citation when one would mend it. It is
   worked out only when a call fails, and once. *)
type citation_note = (string * Diagnostic.suggestion option) option Lazy.t

(* What every method of one run of a script reads: what the run was started
   with and the automation derived from it, each computed once. *)
type invocation = {
  theory : Theory.t;
  names : Theory.t;  (* The theory a script's names are read in. *)
  hygienic : bool;  (* Whether this run is a macro's script, read in the macro's theory. *)
  abbreviations : (string * Kernel.term) list;
  reading_abbreviations : (string * Kernel.term) list;
  control : Search_control.t;
  environment : Environment.snapshot;
  dictionaries : Dictionary_matching.dictionaries;
  reasoner : Rules.ruleset;
  theory_simplifier : Simp.simpset;
  simplifier : Simp.simpset;
  computation : Algebra_laws.environment -> Computation.environment;
  chained_values : Fact_value.t list;
  values : Fact_value.t list;  (* The calling proof's annotated facts, whose case names [induct] reads. *)
  on_induction : (predicates:int -> Fact_value.t -> unit) option;
  context_facts : Kernel.thm list;
  context_fact : (Kernel.thm -> bool) Lazy.t;
      (* Whether a theorem is physically one of [context_facts], built at
         the first method that sets the context aside: a locale's context
         holds tens of thousands of facts, and every such method asks of
         each of them. *)
  premise_statements : Kernel.term list;
  steps : int ref;
  max_steps : int;
  start_inner : Tactics.goal -> Proof_state.t;  (* A state for a macro's script, sharing this run's validation. *)
  extensions : extension list;
  on_occurrences : (Parser.occurrence list -> unit) option;
  observing : bool;
  observations : observation list ref;
  notes : citation_note list ref;
      (* What the calls' citations may have to say should a call fail,
         newest first ({!cite_fact}). *)
  reached : (int * int, unit) Hashtbl.t;
      (* The calls of the script run at least once, by their extents,
         whether or not they succeeded or their effect was kept. *)
      (* The selected execution only: a failed alternative or the terminating
         attempt of repeat must not appear as a successful step. The method
         step limit also bounds the retained observation count. *)
}

(* A hygienic macro reads its terms as its own theory does: none of the calling
   proof's fixed variables or assumptions reach them. *)
let reading_fixed {hygienic; _} (goal : Tactics.goal) = if hygienic then [] else goal.ctx
let reading_assumptions {hygienic; _} goal = if hygienic then [] else Tactics.goal_hypotheses goal

let guarded {control; _} tactic goal = Search_control.step control; tactic goal

type timed_call = { range : Source.range; name : string; seconds : float; steps : int; budget : int }

type timed_calls = { slowest : timed_call list; seconds : float; count : int }

(* The calls a recording domain is timing, the outermost of each script
   only: a macro's body runs inside its call. *)
type recorder = { mutable kept : timed_call list; mutable total : float; mutable counted : int; mutable running : bool }

let recorder_key : recorder option Domain.DLS.key = Domain.DLS.new_key (fun () -> None)

let slowest_calls = 3

let recording_calls action =
  let previous = Domain.DLS.get recorder_key in
  let recorder = {kept = []; total = 0.; counted = 0; running = false} in
  Domain.DLS.set recorder_key (Some recorder);
  let value = Control_exception.cleanup_first ~finally:(fun () -> Domain.DLS.set recorder_key previous) action in
  value, {slowest = recorder.kept; seconds = recorder.total; count = recorder.counted}

let remember_call (recorder : recorder) (call : timed_call) =
  recorder.total <- recorder.total +. call.seconds;
  recorder.counted <- recorder.counted + 1;
  let longer (first : timed_call) (second : timed_call) = Float.compare second.seconds first.seconds in
  recorder.kept <- List.filteri (fun index _ -> index < slowest_calls) (List.stable_sort longer (call :: recorder.kept))

(* Time one call of a script, as the recorder of the calling domain, if
   it has one, measures it. A call that fails or is stopped is measured
   too. *)
let time_call {control; _} range name run goal =
  match Domain.DLS.get recorder_key with
  | Some recorder when not recorder.running ->
      recorder.running <- true;
      let timer = Runtime_memory.start_timer () and steps = Search_control.used control in
      Control_exception.cleanup_first ~finally:(fun () ->
          recorder.running <- false;
          remember_call recorder {range; name; seconds = Runtime_memory.working_seconds timer;
                                  steps = Search_control.used control - steps;
                                  budget = Search_control.maximum_steps control}) (fun () -> run goal)
  | Some _ | None -> run goal

(* A diagnostic on what a method was given, at the argument it is about. *)
let reject range message = raise (Elaboration (error Diagnostic.Proof_argument range message))

let elaborate range action =
  try action () with Refusal.Refused {reason = message; _} ->
    raise (Elaboration (error Diagnostic.Proof_method range message))

let restore (goal : Tactics.goal) = {goal with asl = goal.asl @ goal.ambient; ambient = []}

let chained_value {chained_values; _} fact =
  Option.value ~default:(Fact_value.make fact)
    (List.find_opt (fun (value : Fact_value.t) -> value.theorem == fact) chained_values)

(* The annotated value of a theorem a goal holds: the chained fact or fact
   of the calling proof it is, with its case names, or the bare theorem. *)
let annotated ({values; _} as invocation) fact =
  match List.find_opt (fun (value : Fact_value.t) -> value.theorem == fact) values with
  | Some value -> value
  | None -> chained_value invocation fact

(* The coherence premises of a statement's sorts, among a goal's facts.
   They say what a class's coherence laws would, and like those they are
   read wherever the dictionaries they relate are fixed: as premises, and
   as equations matching may read backwards. *)
let coherence_facts {theory; _} (goal : Tactics.goal) =
  Proof_facts.coherence_facts (Theory.syntax theory) goal.ctx (List.map snd (goal.asl @ goal.ambient))

let dictionaries_at ({dictionaries; _} as invocation) goal = match coherence_facts invocation goal with
  | [] -> dictionaries
  | facts -> Dictionary_matching.add_equations dictionaries facts

(* A fact stated over a sort without its coherence premises, which the
   goal's own and the classes' coherence laws discharge; the fact itself
   when it has none such. *)
let cohered ({theory; _} as invocation) (goal : Tactics.goal) fact =
  Proof_facts.discharge_coherence ~syntax:(Theory.syntax theory) ~fixed:goal.ctx
    ~dictionaries:(dictionaries_at invocation goal) fact

(* The goal a method that reads its assumptions is given: the context is
   set aside as ambient, where a named fact can still be cited, and a fact
   that is both chained and named is a premise once. *)
let goal_premises ({context_fact; _} as invocation) (goal : Tactics.goal) =
  let coherence = coherence_facts invocation goal in
  let context_fact = Lazy.force context_fact in
  let ambient th = context_fact th && not (List.memq th coherence) in
  let rec split seen premises aside = function
    | [] -> List.rev premises, List.rev aside
    | (_, th as entry) :: rest ->
        if ambient th || Term_set.mem (Kernel.conclusion th) seen
        then split seen premises (entry :: aside) rest
        else split (Term_set.add (Kernel.conclusion th) seen) (entry :: premises) aside rest in
  let premises, aside = split Term_set.empty [] [] goal.asl in
  {goal with asl = premises; ambient = aside @ goal.ambient}

let on_premises invocation tactic goal =
  let subgoals, justify = tactic (goal_premises invocation goal) in
  List.map restore subgoals, justify

(* Isabelle's assumption: a premise of the goal, a chained fact, or an
   assumption of the context, but not a fact the context proved. *)
let assumption ({control; _} as invocation) goal =
  (* An assumption, or one of the conjuncts an obtain or a case splits one into. *)
  let rec conjuncts t = match Syntax.as_conjunction t with
    | Some (l, r) -> t :: conjuncts l @ conjuncts r
    | None -> [t] in
  (* Only assume, obtain and a case give a theorem hypotheses, so a fact
     whose one hypothesis it states, or states a conjunct of, follows from
     one assumption by conjunct elimination alone: its shape is its
     provenance, and no record of how it was introduced is needed. *)
  let assumed (_, th) = match Kernel.hypotheses th with
    | [h] -> List.exists (Kernel.alpha_equal (Kernel.conclusion th)) (conjuncts h)
    | _ -> false in
  (* A rule leaves the variables of its premises that its conclusion does
     not determine as an existential over those premises; as Isabelle's
     assumption instantiates schematic variables, the premises are then
     met by assumptions that agree on one instantiation. *)
  let instantiated dictionaries facts (goal : Tactics.goal) =
    let variables, body = Syntax.strip_exists goal.w in
    if variables = [] then Refusal.refuse "assumption: no assumption proves the goal";
    let fixed = Kernel.term_type_variables goal.w in
    let lconsts = List.filter (fun v -> not (List.exists (Kernel.alpha_equal v) variables)) (Kernel.free_variables body) in
    let rec parts t = match Syntax.as_conjunction t with
      | Some (l, r) -> l :: parts r
      | None -> [t] in
    let rec meet subst proofs = function
      | [] -> Some (subst, List.rev proofs)
      | part :: rest ->
          let part = Kernel.substitute subst part in
          List.find_map (fun (_, th) ->
              Search_control.step control;
              match Dictionary_matching.term_match_opt ~fixed ~dictionaries lconsts part (Kernel.conclusion th) with
              | Some (tmi, []) when List.for_all (fun (_, v) -> List.exists (Kernel.alpha_equal (Kernel.var_term v)) variables) tmi ->
                  meet (tmi @ subst) (th :: proofs) rest
              | _ -> None) facts in
    let attempt conjuncts = match meet [] [] conjuncts with
      | Some (subst, proofs) ->
          (* A variable no conjunct mentions has no witness among the facts. *)
          let witnesses = List.filter_map (Syntax.replacement subst) variables in
          if List.compare_lengths witnesses variables <> 0 then None else
          let proof = Logic.list_conj proofs in
          let body = Kernel.substitute subst body in
          (match Rewrite.dictionaries_equal dictionaries (Kernel.conclusion proof) body with
           | Some equality ->
               Some (Logic.exists_chain goal.w witnesses (Kernel.equality_modus_ponens equality proof))
           | None -> None)
      | None -> None in
    match (match attempt [body] with Some th -> Some th | None -> attempt (parts body)) with
    | Some th -> accept_tac th goal
    | None -> Refusal.refuse "assumption: no assumption proves the goal" in
  on_premises invocation (fun (goal : Tactics.goal) ->
      let dictionaries = dictionaries_at invocation goal in
      let facts = goal.asl @ List.filter assumed goal.ambient in
      (* An instantiated class rule can spell an assumption through a
         superclass route. Its checked dictionary equations bridge that
         spelling without changing which assumptions are available. *)
      let accept (_, th) goal =
        accept_tac (Rewrite.dictionaries_bridge dictionaries goal.w th) goal in
      try first (List.map accept facts) goal
      with Refusal.Refused _ -> instantiated dictionaries facts goal) goal

let record {observing; observations; _} range before after =
  if observing then observations := {range; before; after} :: !observations

(* A hygienic macro's ranges lie in the macro's own source, not the text
   being checked, so only its caller's citations are recorded. *)
let cited {hygienic; on_occurrences; names; _} (goal : Tactics.goal) ~written site (fact : Theory.fact) =
  if not hygienic then Option.iter (fun report ->
      let name = Ident.to_string fact.name in
      (* A citation by a qualified name is also reported as one a shorter
         spelling might write, which no label of the goal's takes. *)
      let shorter () = Proof_facts.shorter_citation names ~bound:goal.bound
          ~local:(fun short -> List.exists (fun (label, _) -> label = short) goal.asl) ~written site fact in
      let qualified = if String.contains (Source.slice site) '.' then [{Parser.range = site; kind = Qualified (name, Fact_name shorter)}] else [] in
      report ({Parser.range = site; kind = Fact name} :: qualified)) on_occurrences

let read_term ({names; reading_abbreviations; control; on_occurrences; _} as invocation) ?expected goal range =
  match Parser.parse_term_range ~abbreviations:reading_abbreviations ?expected ?on_occurrences ~cancelled:(fun () -> Search_control.poll control; false)
      (Theory.syntax names) ~scope:(Theory.scope names) ~fixed:(reading_fixed invocation goal)
      ~assumptions:(reading_assumptions invocation goal) range with
  | Ok term -> term
  | Error diagnostic -> raise (Elaboration diagnostic)

(* A fact a method names, as annotated values when [annotate] says so, as
   [induct] reads its rule's case names, and otherwise as bare theorems. *)
let local_value ~annotate invocation fact = if annotate then annotated invocation fact else Fact_value.make fact

let fact_values ~annotate (fact : Theory.fact) = if annotate then fact.values else List.map Fact_value.make fact.theorems

(* A theory fact a call cites at its goal's grade ({!Theory.cite}) by the
   name written at [site], noting the members of a rule set it leaves out,
   and, in a locale, the open locale's copy of a fact an ancestor locale
   declares, which a failure names with an edit to cite it
   ({!Theory.copy_note}). *)
let cite_fact invocation (goal : Tactics.goal) site name =
  Option.map (fun ((fact : Theory.fact), omitted) ->
      if omitted <> [] then begin
        let note = Printf.sprintf "the rule set %s leaves out its members above the goal's grade %s: %s"
            (Ident.to_string fact.name) (World_name.name goal.bound)
            (String.concat ", " (List.map (fun theorem ->
                 Printf.sprintf "%s (grade %s)"
                   (Printer.string_of_term_in (Printer.options (Theory.syntax invocation.names)) (Theory.scope invocation.names)
                      (Kernel.conclusion theorem))
                   (World_name.name (Tactics.support theorem))) omitted)) in
        Proof_trace.event Proof_trace.Event "rule set members left out" (fun () -> note);
        invocation.notes := Lazy.from_val (Some (note, None)) :: !(invocation.notes)
      end;
      if Option.is_some (Theory.target invocation.names) then
        invocation.notes := lazy (Option.map (fun (note, spelling) ->
            let spelling = Ident.to_string spelling in
            note, if invocation.hygienic then None
              else Some {Diagnostic.title = "Cite the open locale's copy as " ^ spelling;
                         edits = [{Diagnostic.range = site; replacement = spelling}]})
            (Theory.copy_note invocation.names name fact)) :: !(invocation.notes);
      fact) (Theory.cite invocation.names ~bound:goal.bound name)

let evaluate_fact ~annotate ({theory; hygienic; control; environment; theory_simplifier; _} as invocation) goal reference =
  let resolve (reference : Fact_expression.t) =
    let name_text = Ident.to_string reference.name in
    let local = if hygienic then [] else List.filter_map (fun (label, th) ->
        if label = name_text then Some (local_value ~annotate invocation th) else None) goal.asl in
    if local <> [] then Some local
    else Option.map (fun (fact : Theory.fact) ->
        cited invocation goal ~written:reference.name reference.site fact; fact_values ~annotate fact)
        (cite_fact invocation goal reference.site reference.name) in
  let term ?expected range = read_term invocation ?expected goal range in
  let stated proposition = if hygienic then None else List.find_map (fun (_, th) ->
      if Kernel.alpha_equal (Kernel.conclusion th) proposition then Some (local_value ~annotate invocation th) else None)
      (goal.asl @ goal.ambient) in
  try Proof_facts.evaluate_values ~elaboration_failure:(function Elaboration _ | Refusal.Refused _ -> true | _ -> false) ~unknown:(fun name -> match Proof_cases.missing_prems_note ~bound:(fun case -> List.mem_assoc case goal.asl) name with
          | Some note -> note | None -> Theory.unknown_fact theory name) ~syntax:(Theory.syntax theory) ~scope:(Theory.scope theory) ~calculation:environment.calculation ~fixed:goal.ctx
        ~coherence:(coherence_facts invocation goal) ~stated ~control ~resolve ~term
        ~simplifier:theory_simplifier [reference]
  with Proof_facts.Rejected diagnostic -> raise (Elaboration diagnostic)

let named_values ~annotate ({names; hygienic; _} as invocation) goal = function
  | Proof_script.Name (name, range) -> elaborate range (fun () ->
      let name_text = Ident.to_string name in
      let local = if hygienic then [] else List.filter_map (fun (label, th) ->
          if label = name_text then Some (local_value ~annotate invocation th) else None) goal.asl in
      match local with
      | _ :: _ -> local
      | [] ->
          match cite_fact invocation goal range name with
          | Some fact -> cited invocation goal ~written:name range fact; fact_values ~annotate fact
          | None -> raise (Elaboration (error Diagnostic.Fact_unknown range (Theory.unknown_fact names name))))
  | Fact reference -> elaborate reference.range (fun () -> evaluate_fact ~annotate invocation goal reference)
  | Term range | Bare_term range -> raise (Elaboration (error Diagnostic.Proof_argument range "expected a fact name"))
  | Modifier {range; _} -> raise (Elaboration (error Diagnostic.Proof_argument range "this method takes no rule sections"))

let named_fact invocation goal argument =
  List.map (fun (value : Fact_value.t) -> value.theorem) (named_values ~annotate:false invocation goal argument)

(* A plain name in a rule section may cite a simplification procedure
   rather than a fact, unless a local fact of the proof takes the name: one
   of the theory's, or, when no fact of the theory takes the name, one the
   methods add to its simpset. Each is cited from the simpset of the theory
   that resolved its name: a method macro's script names the procedures its
   own theory registers, as it names that theory's facts, whether or not the
   calling theory imports their owner. *)
let cited_procedure {names; hygienic; theory_simplifier; _} goal (reference : Fact_expression.t) =
  let name_text = Ident.to_string reference.name in
  if reference.transformations <> [] || Option.is_some reference.index || Option.is_some reference.literal
     || (not hygienic && List.exists (fun (label, _) -> label = name_text) goal.Tactics.asl)
  then None
  else match Theory.resolve_procedure names reference.name with
    | Some procedure ->
        Some (procedure, if hygienic then (Theory.environment names).simplifier else theory_simplifier)
    | None when Simp.citable_proc theory_simplifier name_text
                && Option.is_none (Theory.resolve_fact names reference.name) -> Some (name_text, theory_simplifier)
    | None -> None

(* A rule's premise or a class-generic fact has type variables and
   dictionaries of its own: the display names each type variable by a Greek
   letter, as the source does, and reads the term's free variables, its
   dictionaries among them, as fixed, so that a dictionary is suppressed
   where it is the one its class resolves to among them. *)
let show {theory; _} (goal : Tactics.goal) term =
  let used = List.concat_map (fun v -> Kernel.type_variables (Kernel.type_of v)) goal.ctx @ Kernel.term_type_variables term in
  let claimed = Notation.is_literal (Theory.syntax theory).notation in
  let greek = List.filter_map (fun name -> if claimed name then None else Some (Kernel.make_type_variable name))
      Notation.greek in
  let renaming, _ = List.fold_left (fun (renaming, used) ty ->
      if List.exists (Kernel.type_equal ty) greek then renaming, used
      else match List.find_opt (fun g -> not (List.exists (Kernel.type_equal g) used)) greek with
        | Some fresh -> (fresh, Kernel.to_type_variable ty) :: renaming, fresh :: used
        | None -> renaming, used) ([], used) (Kernel.term_type_variables term) in
  let term = Kernel.instantiate renaming term in
  Printer.diagnostic_term_in {(Printer.options (Theory.syntax theory)) with fixed = Kernel.free_variables term}
    (Theory.scope theory) term

(* A class-generic theorem leaves its dictionaries and its own type
   variables implicit, as the source writes it: [exact] supplies them as
   the goal needs, as Isabelle's schematic type variables are, and nothing
   the theorem quantifies explicitly. *)
let exact_implicit ({theory; _} as invocation) name theorem (goal : Tactics.goal) =
  let dictionaries = dictionaries_at invocation goal in
  let dictionary v = Option.is_some (Dictionary.class_of (Theory.syntax theory) (Kernel.type_of v)) in
  let instance theorem =
    if Matching.eta_equal (Kernel.conclusion theorem) goal.w then Some theorem
    else try Some (Rules.implicit_instance ~dictionaries ~implicit:dictionary theorem goal) with Refusal.Refused _ -> None in
  let theorem = match instance theorem with
    | Some instance -> instance
    | None ->
        match cohered invocation goal theorem with
        | plain when plain != theorem -> Option.value ~default:theorem (instance plain)
        | _ -> theorem in
  (* A fact that says what the goal says once both have their dictionaries
     reduced, as a simplified fact writes [Zero] for the natural [0], proves
     it, as [assumption] accepts it. *)
  let theorem =
    if Matching.eta_equal (Kernel.conclusion theorem) goal.w then theorem
    else try Rewrite.dictionaries_bridge dictionaries goal.w theorem with Refusal.Refused _ -> theorem in
  exact name theorem goal

(* The label of the open locale's assumption that a rule's premise states,
   its variables other than the goal's fixed ones taken as the rule's own:
   the context already discharges it, so a rule that keeps it as a premise
   is a fact of another locale, not the open locale's copy of it. *)
let locale_assumption {names; _} (goal : Tactics.goal) premise =
  match Theory.target names with
  | None -> None
  | Some (_, specification) ->
      Work_budget.uncharged (fun () -> List.find_map (fun (label, assumption) ->
          match Matching.first_order goal.ctx premise assumption with
          | _ -> Some label
          | exception (Matching.Match_miss _ | Refusal.Refused _) -> None) (Locale.assumptions specification))

(* Facts chained into a rule method discharge the rule's premises in order,
   as Isabelle's rule methods use theirs: each is matched against the next
   premise, which may instantiate the rule, before the rule meets the goal. *)
let supply ({theory; chained_values; _} as invocation) name goal facts rule =
  let dictionaries = dictionaries_at invocation goal in
  snd (List.fold_left (fun (index, rule) fact ->
      Tactics.admit name goal fact;
      let fact_text () = show invocation goal (Kernel.conclusion fact) in
      match Proof_facts.premise_of rule with
      | None -> refuse name (Printf.sprintf "the rule has no premise left for the %s chained fact %s"
                               (Proof_facts.ordinal index) (fact_text ()))
      | Some premise ->
          (* A class law resolved at the goal's dictionaries by its type
             variable's name may be wanted at another type: it is tried
             as stated too. *)
          let discharge fact = Rules.discharge_premise ~dictionaries ~fixed:goal.ctx rule fact in
          match (try discharge fact with Refusal.Refused _ as failure ->
                   match Fact_value.general fact chained_values with
                   | Some law -> (try discharge law with Refusal.Refused _ -> raise failure)
                   | None ->
                       match cohered invocation goal fact with
                       | plain when plain != fact -> (try discharge plain with Refusal.Refused _ -> raise failure)
                       | _ -> raise failure) with
          | rule -> index + 1, rule
          | exception Refusal.Refused _ ->
              let fact_shown = fact_text () and premise_shown = show invocation goal premise in
              refuse name (Printf.sprintf "the %s chained fact %s does not match the rule's premise %s%s%s"
                             (Proof_facts.ordinal index) fact_shown premise_shown
                             (let missing = Proof_facts.missing_instance ~scope:(Theory.scope theory) (Theory.syntax theory) rule premise (Kernel.conclusion fact) in
                              if missing <> "" then missing
                              else if fact_shown <> premise_shown then ""
                              else match Proof_report.distinction theory dictionaries ~fixed:goal.ctx (Kernel.conclusion fact) premise with
                                | Some parts -> ", which displays alike but differs in " ^ parts
                                | None -> "")
                             (match locale_assumption invocation goal premise with
                              | Some label ->
                                  Printf.sprintf ", which is the open locale's assumption %s, already discharged by its context: \
                                                  the rule keeps it as a premise, as a fact of another locale does" label
                              | None -> "")))
      (1, rule) facts)

(* The goal is matched against the rule's conclusion before the facts
   meet its premises, so that a variable the goal fixes is fixed as the
   goal writes it: ?f x = ?f y against a ⋅ x = a ⋅ y settles ?f as the
   eta-short (⋅) a, and the subgoals the facts leave then say what the
   goal says rather than an eta-variant of it. Where the goal does not settle the
   conclusion that way — it is an implication the rule concludes, or the
   goal and the facts decide the rule only together — the facts are
   matched against the rule as it stands. *)
let introduce_with ({theory; control; _} as invocation) facts rule (goal : Tactics.goal) =
  let dictionaries = dictionaries_at invocation goal in
  let as_stated () = Rules.rule_tactic ~dictionaries ~step:(fun () -> Search_control.step control) (supply invocation "rule" goal facts rule) goal in
  (* A rule that fails for want of an instance its conclusion needs at the
     goal's types, one that no import makes visible, says so. *)
  let explained () =
    try as_stated () with Refusal.Refused {reason = message; _} as failure ->
      let _, body = Syntax.strip_forall (Kernel.conclusion rule) in
      let missing = Proof_facts.missing_instance ~scope:(Theory.scope theory) (Theory.syntax theory) rule
          (snd (Syntax.strip_implications body)) goal.w in
      if missing = "" || Text.contains message missing then raise failure else Refusal.refuse (message ^ missing) in
  if facts = [] then explained ()
  else match Rules.conclude ~dictionaries rule goal with
    | concluded -> (try Rules.rule_tactic ~dictionaries ~step:(fun () -> Search_control.step control) (supply invocation "rule" goal facts concluded) goal
                    with Refusal.Refused _ -> explained ())
    | exception Refusal.Refused _ -> explained ()

(* A rule method with no rule named takes the first registered introduction
   rule that applies. *)
let any_introduction ({reasoner; _} as invocation) facts (goal : Tactics.goal) =
  let rec attempt = function
    | [] -> refuse "rule" (if facts = [] then "no introduction rule applies to the goal"
                           else "no introduction rule applies to the goal and the chained facts")
    | candidate :: rest ->
        (try introduce_with invocation facts (Rules.thm_of candidate) goal with Refusal.Refused _ -> attempt rest) in
  attempt (Rules.intro_candidates reasoner goal)

(* [intro] on a goal with no parameter or premise of its own, as a defined
   predicate such as [s ⊆ t] is, opens it with the one introduction rule the
   reasoner registers for it, and then introduces what that rule leaves, the
   parameter and premise of [∀x ∈ s. x ∈ t]. Where no rule applies, or
   several do, as for [x ∈ s ∪ t], the goal has no one way to be introduced
   and the method refuses it as before. *)
let introduce_structure ~guarded ({reasoner; _} as invocation) (goal : Tactics.goal) =
  let structural = Syntax.is_forall goal.w || Syntax.is_implication goal.w
                   || Syntax.is_negation goal.w in
  if structural then introduce ~guarded goal else
  (* Each candidate is tried once: the one that alone applies is used as
     its trial left the goal, not applied again. *)
  let applicable = List.filter_map (fun candidate ->
      match introduce_with invocation [] (Rules.thm_of candidate) goal with
      | introduced -> Some introduced
      | exception Refusal.Refused _ -> None)
      (Rules.intro_candidates reasoner goal) in
  match applicable with
  | [ introduced ] -> then_ (fun _ -> introduced) (try_ (repeat (guarded (gen_tac <|> disch_tac)))) goal
  | [] -> introduce ~guarded goal
  | _ :: _ :: _ ->
      refuse "intro" "the goal has no parameter or premise to introduce, and several introduction rules apply to it; name one with rule"

(* An elimination with chained facts takes the first as its major premise,
   rather than searching the assumptions for one, and the rest for the
   premises that follow it. What the facts leave of the rule is applied
   with ⊤ standing as its major premise, so that its minors become subgoals
   just as they do when an assumption is eliminated; the fact eliminated
   leaves the subgoals. Where the facts have settled what an elimination
   rule concludes, what is left is an ordinary rule for the goal. *)
let eliminate_with ({control; dictionaries; _} as invocation) name tactic facts rule (goal : Tactics.goal) =
  let rec conclusion term = match Syntax.as_implication term with
    | Some (_, consequent) -> conclusion consequent
    | None -> term in
  match facts with
  | [] -> tactic rule goal
  | major :: _ ->
      let rest = supply invocation name goal facts rule in
      let binders, body = Syntax.strip_forall (Kernel.conclusion rest) in
      if name = "erule" && not (List.exists (Kernel.alpha_equal (conclusion body)) binders) then
        Rules.rule_tactic ~dictionaries ~step:(fun () -> Search_control.step control) rest goal
      else
        let variables, body = Logic.specialise_all_variables [] rest in
        let rule = Logic.generalise_list variables (Logic.discharge Syntax.truth_term body) in
        let kept = List.filter (fun (_, th) -> th != major) goal.asl in
        let subgoals, justify = tactic rule {goal with asl = ["", Logic.truth]} in
        List.map (fun (subgoal : Tactics.goal) -> {subgoal with asl = subgoal.asl @ kept}) subgoals, justify

(* A goal equating two terms that differ only in dictionaries which agree by
   coherence, one reaching an instance no import makes visible, cannot be
   closed: the equations relating the dictionaries are the hidden
   instance's. Searching for a proof would only exhaust the budget. *)
let unrelated_dictionaries {theory; _} (goal : Tactics.goal) =
  let syntax = Theory.syntax theory in
  let _, body = Syntax.strip_forall goal.w in
  match Syntax.as_equation (snd (Syntax.strip_implications body)) with
  | Some (left, right) when not (Kernel.alpha_equal left right) && Dictionary.equal_up_to_coherence syntax left right ->
      (match Dictionary.hidden_route syntax left with
       | Some _ as found -> found
       | None -> Dictionary.hidden_route syntax right)
  | _ -> None

(* What the arithmetic methods, and the arithmetic step of auto and force,
   compute with. A refusal prints the goal's terms as its display does, with
   the goal's variables fixed so that their dictionaries stay hidden. The
   coherence premises of the goal's sorts are read as they are for a rule, so
   that a law registered at one class of a sort meets an operation reached
   through another; a law proved by one rests on it as a hypothesis. *)
let algebra ({theory; control; _} as invocation) goal =
  let environment = Theory.algebra theory ~control ~show:(show invocation goal) in
  match coherence_facts invocation goal with
  | [] -> environment
  | facts ->
      let cohere (environment : Algebra_laws.environment) =
        let dictionaries = Dictionary_matching.add_equations environment.dictionaries facts in
        {environment with dictionaries; simplifier = Simp.with_dictionaries environment.simplifier dictionaries} in
      {(cohere environment) with ancestry = Option.map (Lazy.map cohere) environment.ancestry}

let linear invocation hypotheses goal = Linear_arithmetic.arithmetic_tactic (algebra invocation goal) hypotheses goal

(* One call of a built-in method, as its table entry reads it. A parenthesised
   word tunes the method rather than naming anything, so [options] are read
   from the source text and never elaborated as terms. *)
type call = {
  facts : Kernel.thm list;
  site : Source.range;
  called : Ident.t;
  arguments : Proof_script.argument list;
  options : (string list * Source.range) list;
}

let call_of ~facts site called arguments =
  let options = List.filter_map (function
      | Proof_script.Term range -> Some (words (Source.slice (Proof_script.contents range)), range)
      | Name _ | Fact _ | Bare_term _ | Modifier _ -> None) arguments in
  {facts; site; called; arguments; options}

let no_arguments {site; arguments; _} tactic =
  match arguments with
  | [] -> tactic
  | _ :: _ -> reject site "this method takes no arguments"

let single_fact invocation {site; arguments; _} method_ =
  let read goal = match List.concat_map (named_fact invocation goal) arguments with
    | [theorem] -> theorem
    | _ -> reject site "expected exactly one theorem" in
  fun goal -> method_ (read goal) goal

(* A method that can take more than one fact takes them in sections, so
   that every fact says what it is for. A bare name here would have to mean
   something by position, and there is no second spelling of that. *)
let sectioned ?simplifier ({reasoner; environment; theory; _} as invocation) {arguments; _} ~default method_ =
  let simplifier = Option.value simplifier ~default:invocation.simplifier in
  List.iter (function
      | Proof_script.Name (_, range) | Fact {range; _} ->
          reject range ("this method takes facts in sections: write "
                        ^ String.concat " or " (List.map (fun bucket -> Attribute.to_string bucket ^ ":") default)
                        ^ " before them")
      | Term _ | Bare_term _ | Modifier _ -> ()) arguments;
  (* Sections are read on each subgoal, so one may name a fact an earlier
     step introduced. *)
  let read goal =
    let reasoner = match coherence_facts invocation goal with
      | [] -> reasoner
      | _ -> Rules.with_dictionaries reasoner (dictionaries_at invocation goal) in
    try Method_rules.of_arguments ~resolve:(named_fact invocation goal) ~procedure:(cited_procedure invocation goal) ~default
        ~simplifier ~reasoner ~syntax:(Theory.syntax theory) ~separation:environment.separation ~wp:environment.wp ~specs:environment.specs arguments
    with Method_rules.Rejected (range, message) -> reject range message in
  fun goal -> on_premises invocation (method_ (read goal)) goal

(* The reasoner builds its own simpset against the request's budget, so its
   sections start from the theory's own rather than from the copy already
   bound to this control. *)
let reasoning ({theory_simplifier; _} as invocation) ({called; _} as call) ~default method_ =
  let run = sectioned ~simplifier:theory_simplifier invocation call ~default method_ in
  fun goal -> Option.iter (refuse (Ident.to_string called)) (unrelated_dictionaries invocation goal); run goal

let count range word = match int_of_string_opt word with
  | Some value when value >= 0 -> value
  | _ -> reject range (word ^ " is not a bound")

(* Whether the simplifier uses the goal's premises and chained facts, and
   whether it rewrites them, spelled and meant as in Isabelle; and the work
   limit of each of its conversions, [(work n)], as [sat] and [smt] spell
   theirs. *)
let simp_options {options; _} =
  List.fold_left (fun (form, work) (option, range) ->
      match option with
      | ["no_asm" | "no_asm_simp" | "no_asm_use"] when Option.is_some form ->
          reject range "simp takes at most one assumption mode"
      | ["no_asm"] -> Some Simp.simp_tactic, work
      | ["no_asm_simp"] -> Some Simp.assumptions_simp_tactic, work
      | ["no_asm_use"] -> Some Simp.full_simp_tactic, work
      | ["work"; _] when Option.is_some work -> reject range "simp has more than one work option"
      | ["work"; value] ->
          (match count range value with
           | 0 -> reject range "work must be positive"
           | value -> form, Some value)
      | _ -> reject range "expected (no_asm), (no_asm_simp), (no_asm_use) or (work n)")
    (None, None) options
  |> fun (form, work) -> Option.value form ~default:Simp.assumptions_full_simp_tactic, work

let search_bounds {called; options; _} allowed =
  let seen = ref [] in
  List.fold_left (fun (depth, limits) (option, range) ->
      match option with
      | [key; value] when List.mem key allowed ->
          if List.mem key !seen then reject range ("duplicate " ^ key ^ " bound");
          seen := key :: !seen;
          let value = count range value in
          if key <> "depth" && value = 0 then reject range (key ^ " must be positive");
          (match key with
           | "depth" -> Some value, limits
           | "steps" -> depth, {limits with Reasoner.safe_steps = value; stated = Reasoner.Steps :: limits.Reasoner.stated}
           | "nodes" -> depth, {limits with Reasoner.search_nodes = value; stated = Reasoner.Nodes :: limits.Reasoner.stated}
           | _ -> reject range (key ^ " is not a search limit"))
      | _ -> reject range (Ident.to_string called ^ " accepts "
                           ^ String.concat ", " (List.map (fun key -> "(" ^ key ^ " n)") allowed)
                           ^ "; this option is not supported")) (None, Reasoner.default_limits) options

let no_options {called; options; _} =
  match options with
  | (_, range) :: _ -> reject range (Ident.to_string called ^ " takes no parenthesised options")
  | [] -> ()

(* The work a solver's [(work n)] requests, read as the solver reads it. *)
let solver_work ~admits_conflicts {called; site; arguments; _} =
  match Proof_script.budget ~method_name:(Ident.to_string called) ~admits_conflicts ~range:site arguments with
  | Ok {work; _} -> work
  | Error (range, message) -> reject range message

(* The steps and nodes a search's bounds request, the depth not being work. *)
let search_work bounds ({options; _} as call) =
  ignore (search_bounds call bounds);
  match List.filter_map (function
      | ["steps" | "nodes"; value], range -> Some (count range value)
      | _ -> None) options with
  | [] -> None
  | values -> Some (List.fold_left (fun total value ->
      if value >= max_int - total then max_int else total + value) 0 values)

let parse_witness invocation {site; arguments; _} =
  (* Any other argument list is malformed. *)
  match[@warning "-4"] arguments with
  | [Proof_script.Term range] | [Name (_, range)] ->
      fun goal ->
        let variable = match Syntax.as_exists goal.Tactics.w with
          | Some (variable, _) -> variable
          | None -> refuse "witness" "the goal is not an existential claim" in
        witness (read_term invocation ~expected:(Kernel.type_of variable) goal range) goal
  | _ -> reject site "witness expects one term; parenthesise a compound expression"

let parse_induct ({theory; _} as invocation) {facts; site; arguments; _} =
  let request = elaborate site (fun () -> Proof_induction.request arguments) in
  fun goal ->
    let principle = Proof_induction.principle_value ~facts ~resolve:(named_values ~annotate:true invocation goal) theory request goal in
    Option.iter (fun report -> report ~predicates:(Proof_induction.predicate_count request) principle) invocation.on_induction;
    let principle = principle.theorem in
    (* A predicate the goal's types do not fit is read as written, so
       that its disagreement with the rule is the error reported. *)
    let term ?expected goal range = match expected with
      | None -> read_term invocation goal range
      | Some _ -> (try read_term invocation ?expected goal range with Elaboration _ -> read_term invocation goal range) in
    on_premises invocation (Proof_induction.tactic ~facts ~syntax:(Theory.syntax theory) ~term request principle) goal

let parse_coinduct ({theory; _} as invocation) {site; arguments; _} =
  (* Any other argument list is malformed. *)
  match[@warning "-4"] arguments with
  | [Proof_script.Term invariant; Name (using, _); principle] when Ident.to_string using = "using" ->
      fun goal ->
        let theorem = match named_fact invocation goal principle with
          | [theorem] -> theorem | _ -> Refusal.refuse "coinduct: expected exactly one principle" in
        let syntax = Theory.syntax theory in
        let expected = Proof_induction.coinduction_type ~syntax theorem goal in
        Proof_induction.coinduct ~syntax (read_term invocation ?expected goal invariant) theorem goal
  | _ -> reject site "coinduct: expected coinduct (invariant) using fact"

let parse_cases ({theory; control; _} as invocation) {site; arguments; _} =
  (* Any other argument list is malformed. *)
  (match[@warning "-4"] arguments with
   | [Proof_script.Term _] | [Bare_term _] | [Name _] -> ()
   | _ -> reject site "cases: expected one term; parenthesise a compound expression");
  let split goal = snd (Proof_induction.case_split ~control ~term:(read_term invocation ?expected:None) theory arguments goal) in
  then_ split (try_ (repeat (guarded invocation (gen_tac <|> disch_tac))))

(* A declaration that says only what it shows has its free variables
   quantified in its goal, so a named rule concluding the body would not
   meet the goal as stated. Where it does not, the goal's parameters are
   fixed one at a time, as [fixes] would have fixed them, until it does;
   where it never does, the failure is the one the goal as stated gave. *)
let introduce_under invocation facts rule =
  let rec attempt (goal : Tactics.goal) =
    try introduce_with invocation facts rule goal with Refusal.Refused _ as failure when Syntax.is_forall goal.w ->
      (try then_ (guarded invocation gen_tac) attempt goal with Refusal.Refused _ -> raise failure) in
  attempt

let parse_rule invocation ({facts; arguments; _} as call) =
  match arguments with
  | [] -> on_premises invocation (any_introduction invocation facts)
  | _ :: _ -> single_fact invocation call (fun rule -> on_premises invocation (introduce_under invocation facts rule))

let parse_elimination name eliminate ({control; _} as invocation) ({facts; _} as call) =
  single_fact invocation call (fun rule ->
      on_premises invocation (fun goal ->
          eliminate_with invocation name
            (eliminate (dictionaries_at invocation goal) (fun () -> Search_control.step control)) facts rule goal))

let parse_resolution ({control; _} as invocation) ({options; _} as call) =
  let given key value default =
    if List.exists (function [word; _], _ -> word = key | _ -> false) options then value else default in
  let _, bounds = search_bounds call ["steps"; "nodes"] in
  let limits = {Resolution.given = given "steps" bounds.safe_steps Resolution.default_limits.given;
                retained = given "nodes" bounds.search_nodes Resolution.default_limits.retained} in
  reasoning invocation call ~default:searching (fun r goal ->
      Resolution.resolution ~control ~limits (Method_rules.formulae goal r) goal)

(* smt proves a goal through the engine route alone (Smt_route): the
   extracted SMT engine proposes a refutation and the kernel replays it. A
   theorem only at a grade above the goal's premises is accepted against the
   goal's own bound. An existential goal is first offered the witnesses of
   the engine's model of its body ({!Smt_witness}), and its instance at them
   is proved as any other smt goal is. The route reads the conditions that
   [drop] decides through the theory's SMT-LIB vocabulary, if it registers
   one ([Smtlib_registration]). *)
let parse_smt ({theory; control; computation; _} as invocation) ({facts; _} as call) =
  let work = solver_work ~admits_conflicts:false call in
  let signature = Theory.signature theory and interfaces = Theory.reflections theory in
  let syntax = Theory.syntax theory in
  let datatypes = syntax.datatypes in
  let vocabulary = List.find_opt (fun (registration : Derivation_registry.registration) ->
      String.equal registration.handler Smtlib_registration.name)
      (Derivation_registry.registrations syntax.derivations) in
  let search = Smt_route.engine ~control ?work () in
  let find goal =
    let arithmetic = algebra invocation goal in
    Smt_witness.witnesses ~control ~signature ~arithmetic ~computation:(computation arithmetic) ~interfaces ~search
      facts goal in
  let attempt goal =
    let arithmetic = algebra invocation goal in
    match Smt_route.prove ~control ~signature ~arithmetic ~computation:(computation arithmetic)
            ~interfaces ~datatypes ?vocabulary ~search facts goal with
    | Proved theorem | Classical theorem -> Tactics.accept_as "smt" theorem goal
    | Refused reason -> Refusal.refuse ("smt: " ^ reason)
    | Defect reason -> Internal_error.violated ("smt: the engine route has a defect: " ^ reason) in
  on_premises invocation (Tactics.then_ (Tactics.repeat Tactics.gen_tac) (Smt_witness.existential ~find attempt))

(* The bound on certified rewrites of compute, [(limit n)], its only
   option. *)
(* The options of compute: the bound on certified rewrites, [(limit n)], at
   most once, and any number of [(opaque t)], each an operation the
   computation keeps folded, given by the range of its term. *)
let compute_options {called; options; _} =
  let name = Ident.to_string called in
  List.fold_left (fun (limit, opaque) (words, range) ->
      match words with
      | ["limit"; _] when Option.is_some limit -> reject range (name ^ " takes at most one option (limit n)")
      | ["limit"; value] -> Some (count range value), opaque
      | "opaque" :: _ :: _ ->
          let inner = Proof_script.contents range in
          let text = Source.slice inner in
          let start = ref (String.length "opaque") in
          while !start < String.length text && String.contains " \t\n\r" text.[!start] do incr start done;
          limit, opaque @ [Source.range inner.source (inner.start + !start) inner.stop]
      | _ -> reject range (name ^ " accepts (limit n) and (opaque t); this option is not supported"))
    (None, []) options

let rewrite_limit call = fst (compute_options call)

(* An operation that [(opaque t)] names: its term with the abstractions of
   an eta-expansion removed, as [λx. -x] is the negation it applies, so
   that it is the constant applied to the leading arguments, such as a
   dictionary, that the computation meets. Anything else, such as a
   variable, a value or an open term, is refused. *)
let opaque_operation range term =
  let binders, body = Syntax.strip_abstractions term in
  let head, arguments = Syntax.strip_applications body in
  let count = List.length binders and given = List.length arguments in
  let leading = List.filteri (fun index _ -> index < given - count) arguments in
  let trailing = List.filteri (fun index _ -> index >= given - count) arguments in
  let operation =
    if given >= count && List.for_all2 Kernel.alpha_equal binders trailing
       && not (List.exists (fun binder -> List.exists (Kernel.is_free_in binder) (head :: leading)) binders)
    then Syntax.make_applications (head, leading) else term in
  let head, _ = Syntax.strip_applications operation in
  if not (Syntax.is_constant head) || Kernel.free_variables operation <> []
     || Option.is_none (Syntax.as_function_type (Kernel.type_of operation)) then
    reject range "compute (opaque t) takes an operation: a constant, applied to no more than its leading \
                  arguments, of a function type, such as ((-) : ℤ → ℤ → ℤ)";
  operation

(* The equations come from the definitions of the constants met, so the only
   section is [add:], equations to compute by besides. *)
let parse_compute ({computation; _} as invocation) ({arguments; _} as call) =
  List.iter (function
      | Proof_script.Modifier {selector; polarity; range; _}
        when selector <> None || polarity <> Proof_script.Add ->
          reject range "compute takes only add: facts, equations to compute by besides the definitions it unfolds"
      | Name _ | Fact _ | Term _ | Bare_term _ | Modifier _ -> ()) arguments;
  let limit, opaque = compute_options call in
  sectioned invocation call ~default:[Attribute.Simp]
    (fun r goal ->
       let opaque = List.map (fun range -> opaque_operation range (read_term invocation goal range)) opaque in
       Computation.compute_tactic ?limit ~opaque (computation (algebra invocation goal)) r.facts goal)

(* The options of certify: the bound on certified rewrites, [(limit n)], a
   native provider's allowance of steps, [(work n)], and the options of the
   registrations' searches, [(word n)], each at most once and in any order.
   Which search options there are, the registrations named say. *)
let certify_options {options; _} =
  let limit, work, searched =
    List.fold_left (fun (limit, work, searched) (option, range) ->
        match option with
        | ["limit"; _] when Option.is_some limit -> reject range "certify has more than one limit option"
        | ["work"; _] when Option.is_some work -> reject range "certify has more than one work option"
        | ["limit"; value] -> Some (count range value), work, searched
        | ["work"; value] ->
            (match count range value with
             | 0 -> reject range "work must be positive"
             | value -> limit, Some value, searched)
        | [word; _] when List.exists (fun (other, _, _) -> other = word) searched ->
            reject range ("certify has more than one " ^ word ^ " option")
        | [word; value] -> limit, work, (word, count range value, range) :: searched
        | _ ->
            reject range "certify accepts (limit n), (work n) and the options (word n) of the registrations' searches")
      (None, None, []) options in
  limit, work, List.rev searched

(* What certify's options request of the theory's step allowance: the sum
   of the bounds it is given. A search's options are no allowance. *)
let certify_request call =
  let limit, work, _ = certify_options call in
  match limit, work with
  | None, None -> None
  | Some bound, None | None, Some bound -> Some bound
  | Some limit, Some work -> Some (if work >= max_int - limit then max_int else limit + work)

(* The registrations are named as the script's theory reads names, so a
   macro's names are its own theory's; the calling theory, which imports
   that theory, supplies them with its computation. *)
let parse_certify ({theory; names; computation; _} as invocation) ({site; arguments; _} as call) =
  let limit, work, searched = certify_options call in
  let registered registry name = Reflection_registry.find (Theory.reflections registry) name in
  let entry name range =
    let exists key = Option.is_some (registered names (Ident.of_string key)) in
    match Namespace.resolve (Theory.scope names) ~exists name with
    | exception Refusal.Refused {reason = message; _} -> reject range message
    | None -> reject range ("certify: " ^ Ident.to_string name ^ " is not a registered reflection")
    | Some canonical ->
        match registered theory canonical with
        | Some entry -> entry
        | None -> reject range ("certify: " ^ Ident.to_string canonical ^ " is not registered where the method runs") in
  let entries = List.filter_map (function
      | Proof_script.Name (name, range) -> Some (entry name range)
      | Term _ -> None
      | Fact _ | Bare_term _ | Modifier _ -> reject site "certify expects the names of registered reflections") arguments in
  if entries = [] then reject site "certify expects the names of registered reflections";
  (* Every registration named must declare each search option given, whose
     value is the natural numeral the source writes. *)
  let options = match searched with
    | [] -> []
    | _ :: _ ->
        let numerals = match Natural_numeral.resolve (Theory.environment theory) with
          | Ok numerals -> numerals
          | Error reason -> reject site ("certify cannot state the values of its options: " ^ reason) in
        List.map (fun (word, value, range) ->
            List.iter (fun (entry : Reflection_registry.entry) ->
                if not (List.mem_assoc word (Reflective_search.option_defaults entry)) then
                  reject range (Printf.sprintf "certify: the registration %s declares no option %s"
                                  (Ident.to_string entry.name) word)) entries;
            word, Natural_numeral.numeral numerals value) searched in
  on_premises invocation (fun goal ->
      Reflective_search.tactic ?limit ?work ~options (computation (algebra invocation goal)) entries goal)

let parse_sat ({theory; control; reasoner; computation; _} as invocation) {facts; site; arguments; _} =
  let {Proof_script.conflicts; work} =
    match Proof_script.budget ~method_name:"sat" ~admits_conflicts:true ~range:site arguments with
    | Ok budget -> budget
    | Error (range, message) -> reject range message in
  on_premises invocation (fun goal ->
      let decision = lazy (Propositional_decision.create (Theory.syntax theory) (computation (algebra invocation goal)) goal) in
      let interfaces = Theory.reflections theory in
      let words = Bitvector_route.tactic ?work ~facts ~interfaces
          (computation (algebra invocation goal)) in
      let circuits goal = Circuit_clauses.create (Theory.syntax theory)
          (computation (algebra invocation goal)) goal in
      (* Bounded natural entries contribute their finite domains as facts. *)
      let propositions goal =
        let domains = Finite_domain.facts (computation (algebra invocation goal)) goal facts in
        Propositional_sat.tactic ?conflicts ~control
          ~signature:(Theory.signature theory) ~dictionaries:(dictionaries_at invocation goal)
          ~inhabitant:(Rules.inhabitant reasoner goal)
          ~decision:(fun term -> (Lazy.force decision) term) ~circuits (facts @ domains) goal in
      (* An existential over finite tables is proved from a model of its
         body, the witness checked by computation ([Sat_witness]). *)
      let datatypes = (Theory.syntax theory).datatypes in
      let witnessed goal =
        if Sat_witness.applies datatypes goal then
          Sat_witness.tactic ?conflicts ~control ~datatypes (computation (algebra invocation goal)) goal
        else propositions goal in
      let direct = Tactics.orelse words witnessed in
      (* Preserve one intact propositional SAT problem whenever it works.
         If it refuses because supported word equations occur below a
         constructive logical shell, introduce that shell with kernel
         rules and let each leaf choose the word or propositional route.
         Atomic failures retain the established direct diagnostic. *)
      let rec solve goal =
        match direct goal with
        | state -> state
        | exception Refusal.Refused {reason = message; _} ->
            if not (Bitvector_route.has_equation ~control interfaces goal) then
              Refusal.refuse message;
            let decompose tactic = Tactics.then_ tactic solve goal in
            if Syntax.is_forall goal.Tactics.w then decompose Tactics.gen_tac
            else if Syntax.is_implication goal.w || Syntax.is_negation goal.w then
              decompose Tactics.disch_tac
            else if Syntax.is_conjunction goal.w then decompose Tactics.conj_tac
            else Refusal.refuse message in
      (* The engine and the word procedures are generated code, called only
         where it was generated for the library's own equations. *)
      Option.iter (fun reason -> Refusal.refuse ("sat: " ^ reason))
        (Native_providers.stale (algebra invocation goal) ~exports:["smt_engine"; "bitvector_compiler"; "bitwise"]);
      solve goal)

(* Both methods use only chained facts and the goal's premises. They are
   separate entries because arith has a Fourier-first fallback, while omega
   starts the discrete solver directly. *)
let parse_arithmetic arithmetic invocation ({facts; _} as call) =
  no_arguments call (on_premises invocation (fun (goal : Tactics.goal) ->
      let premises = List.filter_map (fun (_, th) ->
          if List.exists (fun fact -> Kernel.alpha_equal (Kernel.conclusion fact) (Kernel.conclusion th)) facts then None
          else Some th) goal.asl in
      arithmetic (algebra invocation goal) (facts @ premises) goal))

(* The separation entailment method: its rules come from [sep:] sections,
   and the simplifier that discharges its pure conditions only from the
   call's [simp:] sections, so that no ambient rule decides a side
   condition. [(discharge …)] orders the dischargers. *)
let parse_sep ({control; theory_simplifier; theory; _} as invocation) ({options; called; _} as call) =
  let names = ["assumption"; "simp"; "omega"] in
  let depth, stop_after, order = List.fold_left (fun (depth, stop_after, order) (option, range) ->
      match option with
      | ["depth"; value] -> count range value, stop_after, order
      | ["stop_after"; value] -> depth, Some (count range value), order
      | "discharge" :: (_ :: _ as words) when List.for_all (fun word -> List.mem word names) words -> depth, stop_after, words
      | _ -> reject range (Ident.to_string called ^ " accepts (depth n), (stop_after n) and (discharge …) naming assumption, simp \
                                                   and omega in the order to try them"))
      (8, None, names) options in
  sectioned ~simplifier:(Simp.clear_simps theory_simplifier) invocation call ~default:[Attribute.Sep] (fun rules goal ->
      let discharger = function
        | "assumption" -> "assumption", assumption invocation
        | "simp" -> "simp", Simp.asm_full_simp_tac_ss rules.simplifier
        | _ -> "omega", (fun (goal : Tactics.goal) ->
            Linear_arithmetic.omega_tactic (algebra invocation goal) (List.map snd goal.asl) goal) in
      let dischargers = List.map discharger order in
      let engine ~wp ~defer_wp (goal : Tactics.goal) =
        Sep_engine.tactic ~wp ~defer_wp {control; specs = rules.specs; rules = rules.separation; depth; dischargers;
                           show = show invocation goal} (Theory.syntax theory) goal in
      let normalise = if Simp.simp_rules rules.simplifier = [] then None else Some (Simp.simp_tac_ss rules.simplifier) in
      let solve = Wp_engine.tactic ~control ~depth ~stop_after ~syntax:rules.syntax ~rules:rules.wp
          ~show:(show invocation) ~introduce:(introduce_with invocation []) ~dischargers ~normalise ~entailment:engine in
      on_premises invocation solve goal)

(* Which goals a script consisting of one call of a method acts on. *)
type scope =
  | Focused_goal
  | Every_goal  (* Every pending goal rather than the focused one, as Isabelle's auto does. *)

type refinement =
  | Unnamed
  | Case_analysis
  | Induction
  | Coinduction of string list

(* A built-in method: its name, the help the editor shows, the goals it acts on,
   how a call of it is read into a tactic, how it refines a structured proof's
   goal into named branches, and the work a call explicitly requests by its
   options, read by the same reader as the method's own. *)
type method_spec = {
  name : string;
  doc : string;
  scope : scope;
  parse : invocation -> call -> Tactics.tactic;
  refinement : refinement;
  request : call -> int option;
}

let parsed ?(scope = Focused_goal) ?(refinement = Unnamed) ?(request = fun _ -> None) name doc parse =
  {name; doc; scope; parse; refinement; request}

let nullary name doc tactic = parsed name doc (fun invocation call -> no_arguments call (tactic invocation))

(* A search taking parenthesised bounds [bounds] and rule sections. *)
let searched ?scope name doc ~bounds ~default search =
  parsed ?scope ~request:(search_work bounds) name doc (fun invocation call ->
      let depth, limits = search_bounds call bounds in
      reasoning invocation call ~default (search invocation ~depth ~limits))

let methods = [
  nullary "intro" "Introduce universal parameters and premises; for a goal with neither, such as s ⊆ t, apply the one registered introduction rule that applies and introduce what it leaves."
    (fun invocation -> introduce_structure ~guarded:(guarded invocation) invocation);
  nullary "ext" "Reduce function equality to pointwise equality." (fun _ -> extensionality);
  nullary "unique" "Split unique existence into existence and uniqueness." (fun _ -> uniqueness);
  nullary "quotient" "Reduce a specification through quotient projections to respecting their relations." (fun {theory; _} -> lift_through_quotients theory);
  parsed "witness" "witness (term): supply an existential witness from the current context." parse_witness;
  parsed ~refinement:Induction "induct" "induct parameter [arbitrary: parameters] [using fact]: apply a checked induction principle, generalising dependent premises." parse_induct;
  parsed ~refinement:(Coinduction ["preservation"; "initial"]) "coinduct" "coinduct (invariant) using fact: prove preservation and initial membership through a checked coinduction rule." parse_coinduct;
  parsed ~refinement:Case_analysis "cases" "cases (term): apply the registered case rule." parse_cases;
  nullary "split" "Split a conjunction or equivalence into subgoals." (fun _ -> split);
  nullary "left" "Prove the left disjunct." (fun _ -> disjunct "left" disj1_tac);
  nullary "right" "Prove the right disjunct." (fun _ -> disjunct "right" disj2_tac);
  nullary "assumption" "Close the goal using a local assumption." assumption;
  nullary "refl" "Prove reflexive equality." (fun _ -> refl_tac);
  nullary "truth" "Prove truth." (fun _ -> truth);
  parsed "exact" "exact fact: close the goal with one theorem, supplying a class-generic theorem's dictionaries and type variables." (fun invocation call -> single_fact invocation call (exact_implicit invocation "exact"));
  parsed "rule" "rule fact: apply one introduction rule, the chained facts proving its first premises in order. \
           Without a fact, the first registered introduction rule that applies." parse_rule;
  parsed "erule" "erule fact: apply one elimination rule to the first chained fact, or else to a matching assumption."
    (parse_elimination "erule" (fun dictionaries step -> Rules.elimination_tactic ~dictionaries ~step ?trace:None));
  parsed "drule" "drule fact: apply one destruction rule to the first chained fact, or else to a matching assumption."
    (parse_elimination "drule" (fun dictionaries step -> Rules.destruct_tactic ~dictionaries ~step ?trace:None));
  parsed "subst" "subst add: facts: substitute equalities once in order." (fun ({control; _} as invocation) call ->
      no_options call;
      sectioned invocation call ~default:[Attribute.Simp] (fun r -> subst_tac ~control r.facts));
  parsed "rewrite" "rewrite add: facts: repeat productive rewrites within the work budget." (fun ({control; _} as invocation) call ->
      no_options call;
      sectioned invocation call ~default:[Attribute.Simp] (fun r -> rewrite_tac ~control r.facts));
  parsed "simp" ~request:(fun call -> snd (simp_options call)) "simp add: facts del: facts only: facts: simplify with the theory's simpset. \
           The goal's premises and chained facts are used and simplified; \
           (no_asm) does neither, (no_asm_simp) only uses them and (no_asm_use) only simplifies them; \
           (work n) sets the work limit of each simplification, 10000 by default." (fun invocation call ->
      let form, work = simp_options call in
      sectioned invocation call ~default:[Attribute.Simp] (fun rules ->
          let simplifier = Option.fold ~none:rules.simplifier ~some:(Simp.with_work_limit rules.simplifier) work in
          form simplifier []));
  searched ~scope:Every_goal "auto" "auto simp: facts intro: facts ...: simplify and search all pending goals using their own assumptions and the registered rules." ~bounds:["depth"; "steps"] ~default:simplifying
    (fun ({control; _} as invocation) ~depth ~limits r ->
       Reasoner.auto ~control ?depth ~limits ~rs:r.reasoner ~ss:r.simplifier ~arith:(linear invocation) []);
  searched "force" "force ...: stronger simplification and classical search." ~bounds:["depth"; "steps"; "nodes"] ~default:simplifying
    (fun ({control; _} as invocation) ~depth ~limits r ->
       Reasoner.force ~control ?depth ~limits ~rs:r.reasoner ~ss:r.simplifier ~arith:(linear invocation) []);
  searched "fast" "fast ...: bounded depth-first rule search." ~bounds:["depth"; "steps"] ~default:searching
    (fun {control; _} ~depth ~limits r -> Reasoner.fast ~control ?depth ~limits ~rs:r.reasoner []);
  searched "best" "best ...: bounded best-first rule search." ~bounds:["depth"; "nodes"] ~default:searching
    (fun {control; _} ~depth ~limits r -> Reasoner.best ~control ?depth ~limits ~rs:r.reasoner []);
  (* Clear the goal up, then search it harder than auto will but without the
     tableau force falls back on. *)
  searched "fastforce" "fastforce ...: clear the goal up, then search it depth-first." ~bounds:["depth"; "steps"] ~default:simplifying
    (fun {control; _} ~depth ~limits r ->
       then_ (try_ (Reasoner.clarsimp ~control ~limits ~rs:r.reasoner ~ss:r.simplifier []))
         (Reasoner.fast ~control ?depth ~limits ~rs:r.reasoner []));
  searched "safe" "safe ...: every step that cannot lose a proof, on every goal." ~bounds:["steps"] ~default:searching
    (fun {control; _} ~depth:_ ~limits r -> Reasoner.safe ~control ~limits ~rs:r.reasoner []);
  searched "clarify" "clarify ...: the safe steps that do not split the goal in two." ~bounds:["steps"] ~default:searching
    (fun {control; _} ~depth:_ ~limits r -> Reasoner.clarify ~control ~limits ~rs:r.reasoner []);
  searched "clarsimp" "clarsimp ...: clarify and simplification, each until the other is done." ~bounds:["steps"] ~default:simplifying
    (fun {control; _} ~depth:_ ~limits r -> Reasoner.clarsimp ~control ~limits ~rs:r.reasoner ~ss:r.simplifier []);
  searched "iprover" "iprover intro: facts ...: bounded intuitionistic proof search." ~bounds:["depth"] ~default:searching
    (fun {control; dictionaries; _} ~depth ~limits:_ r goal ->
       Iprover.iprover ~control ?depth ~dictionaries ~inhabitant:(Rules.inhabitant r.reasoner goal)
         (Method_rules.formulae goal r) goal);
  (* Only the rules the call offers are hint rules: the theory's registered
     introduction rules are the reasoner's, and would swamp a resolution that
     follows the order it is given. *)
  searched "backchain" "backchain intro: rules ...: solve the existential obligations of the goal by resolution with unification, against the goal's premises and the rules offered, each rule applied backwards, the one that leaves the fewest unknowns first and otherwise in the order given; an obligation nothing fixes is left as a subgoal." ~bounds:["depth"] ~default:[Attribute.Intro]
    (fun {control; dictionaries; _} ~depth ~limits:_ r goal ->
       Backchain.backchain ~control ?depth ~dictionaries ~inhabitant:(Rules.inhabitant r.reasoner goal) r.facts goal);
  (* A rule keeps its bucket's direction unless the call names it without one,
     as [add: f] does; then it is used like a chained fact. *)
  searched "blast" "blast intro: facts elim!: facts ...: bounded classical tableau search." ~bounds:["depth"] ~default:searching
    (fun {control; dictionaries; _} ~depth ~limits:_ r goal ->
       let directed rules = List.filter (fun rule -> not (List.memq rule r.cited)) rules in
       Blast.blast ~control ?depth ~dictionaries ~introductions:(directed (Rules.intro_rules r.reasoner))
         ~eliminations:(directed (Rules.elim_rules r.reasoner)) ~inhabitant:(Rules.inhabitant r.reasoner goal)
         (Method_rules.formulae goal r) goal);
  parsed "resolution" ~request:(search_work ["steps"; "nodes"]) "resolution (steps n) (nodes n) add: facts ...: bounded classical superposition over first-order clauses." parse_resolution;
  (* An identity is proved for all values of its variables, so ring introduces
     the goal's outer universals itself, as after ext. *)
  nullary "ring" "Prove an equation in a commutative ring or semiring by normalising both sides to one polynomial over opaque atoms; an equational assumption rewrites a multiple of one side, preferably a monomial, to the other." (fun invocation ->
      on_premises invocation (Tactics.then_ (Tactics.repeat Tactics.gen_tac)
                                (fun goal -> Ring.ring_tactic (algebra invocation goal) goal)));
  (* As ring, field introduces the goal's outer universals itself. *)
  nullary "field" "Prove an equation in a commutative field by clearing denominators: quotients and inverses are brought down to inverses of their factors, both sides are multiplied by the product of the denominators' largest powers, and ring decides the polynomials left. Each denominator must be nonzero: by a fact g ≠ 0 of the goal with g equal to it up to sign, or a monomial having it as a factor, or for a numeral by a registered law; any other is left as a subgoal." (fun invocation ->
      on_premises invocation (Tactics.then_ (Tactics.repeat Tactics.gen_tac)
                                (fun goal -> Field.field_tactic (algebra invocation goal) goal)));
  nullary "bitwise" "Prove an equation between expressions built from variables, the zero and all-ones constants, AND, OR, XOR and NOT, at any type with the laws of a Boolean ring, by normalising both sides to a canonical exclusive disjunction of conjunctions of atoms; other subterms are atoms." (fun invocation ->
      on_premises invocation (fun goal -> Bitwise.bitwise_tactic (algebra invocation goal) goal));
  parsed "smt" ~request:(solver_work ~admits_conflicts:false) "smt (work n): prove ordinary goals through the extracted SMT engine, whose refutations the kernel replays. A goal that no law decides follows from its premises by chaining over the refutation's lemmas, and two arrays that an extensionality lemma equates are first proved equal pointwise; reductio, or an extensionality lemma that remains, is used only where the goal's grade admits C. The optional positive work bound is the engine search's allowance of extracted steps, one million by default; caller limits still apply. Focused premises and chained facts supply the evidence, the engine instantiating universal ones at the problem's terms, each instance replayed by ∀-elimination; bounded search preserves the original statement, hypotheses and grade and is not a complete SMT decision procedure. Machine words of a numeral width are read as bit-vectors through the interface of Logic.SMT.BitVector.Theory.Reflection; words that only the registered word interface reads are left to sat." parse_smt;
  parsed "compute" ~request:rewrite_limit "compute (limit n) (opaque t) add: facts: evaluate a closed computation over Booleans, numerals, lists, pairs, options and records by the equations of the functions it calls, each step a kernel inference, and close the proposition or equation it forms when it computes to true; only the equations the theory's imports make visible are used." parse_compute;
  parsed "certify" ~request:certify_request "certify (limit n) (work n) (word n) names: close the goal by registered certified searches, in order: match a claim rule of the registration, run its untrusted search for a certificate, with the values of the options (word n) the registrations declare in place of their defaults, natively by a registered provider, or in the kernel by computation when no provider is registered or the provider generated for the visible equations cannot run, with a fallback warning unless the registration declares a kernel_search, which the kernel computes by design; a native search that spends its allowance, a certificate of such a provider that the checker refuses, and a build whose every provider was generated for other equations end the claim instead. Then check that certificate by computation through the registered soundness theorem, using only the visible and exported equations. The limit bounds the certified rewrites of each computation, five million by default; the work is a native search's allowance of steps, by default the limit. Library macros give these calls their family names." parse_certify;
  parsed "sat" ~request:(solver_work ~admits_conflicts:true) "sat (conflicts n) (work n): prove registered fixed-width word equations, and Boolean equalities of two zero observations of registered words, by checked bitvector compilation, monitored native SAT search and kernel certificate replay, including equations beneath universal quantifiers, implications, negations and conjunctions; or prove an ordinary propositional goal from its premises and chained facts by the propositional route, which clausifies local definitions at fresh defined variables and reflected Boolean gates by their truth tables, once each. Logical decomposition is tried only after the intact propositional problem refuses, so one native SAT problem remains the default. Deterministic reasoning, checked Boolean decisions and equality tests preserve I proofs; other classical steps require a bound admitting C. The conflicts option bounds the conflicts of propositional search, ten thousand by default, and may be zero; a positive work allowance sets the word route's budget and raises the call's and the theory's step allowances, which bound clausification, search and replay on both routes. The options may appear in either order." parse_sat;
  nullary "evaluate" "Evaluate closed arithmetic on numerals over ℕ, commutative rings and ordered fields, bit operations and shifts, and values modulo the characteristic of a ring such as a machine word, and decide comparisons of the values, computing on binary digits." (fun invocation goal -> Evaluation.evaluate_tactic (algebra invocation goal) goal);
  parsed "sep" "sep (depth n) (stop_after n) (discharge …) wp: introductions spec: contracts sep: rules simp: facts: rewrite program goals with the cited simp rules, introduce matching assertions backwards through [wp] rules and prove an entailment P ⊢ Q of a registered separation logic by cancelling the atoms of Q against those of P, up to associativity, commutativity and the unit: pure atoms of P become assumptions and its existential witnesses are fixed; existential atoms of Q are opened with witnesses the cancellation determines; an atom no atom of P matches is reached by rewriting P with [sep] rules, at most depth of them on a branch, 8 by default; what is left of P is framed into true or a bare existential of Q. Pure conditions are tried by assumption, simp with the call's simp: sections only, then omega, or in the order (discharge …) names; those left, and a residual F ⊢ emp, become subgoals. A goal atom nothing cancels is reported with why each candidate failed." parse_sep;
  parsed "arith" "Prove linear arithmetic over natural numbers, ordered rings and fields using the chained facts and the goal’s premises. Graded tries Fourier–Motzkin elimination or a generated simplex solver and can fall back to omega for integer constraints. The kernel checks the refutation." (parse_arithmetic Linear_arithmetic.arithmetic_method_tactic);
  parsed "omega" "Prove linear arithmetic over integers and natural numbers using the chained facts and the goal’s premises. The method handles sums, multiplication by numerals, div and mod by numerals, truncated subtraction and logical combinations of comparisons. The kernel replays each refutation. Search can stop at a resource limit." (parse_arithmetic Linear_arithmetic.omega_tactic);
]

let documentation =
  List.map (fun (spec : method_spec) -> spec.name, spec.doc) methods
  @ ["try", "try method: keep the original goal on ordinary method failure."; "repeat", "repeat method: repeat while the method makes progress."]

module Method_names = Map.Make (String)

let method_table =
  List.fold_left (fun table (spec : method_spec) -> Method_names.add spec.name spec table) Method_names.empty methods

let builtin_method name = match Ident.components name with
  | [word] -> Method_names.find_opt word method_table
  | _ -> None

let builtin_call invocation ~facts site name arguments =
  Option.map (fun (spec : method_spec) -> spec.parse invocation (call_of ~facts site name arguments)) (builtin_method name)

let saturating_steps allowance work = if work >= max_int - allowance then max_int else allowance + work

let requested_work site name arguments =
  match builtin_method name with
  | None -> None
  | Some spec ->
      match spec.request (call_of ~facts:[] site name arguments) with
      | Some work when work > 0 -> Some work
      | Some _ | None -> None
      | exception Elaboration _ -> None

(* The built-in method a script consists of one call of. *)
let called_method (script : Proof_script.t) = match script.node with
  | Call (name, _) -> builtin_method name
  | Then _ | Or_else _ | Try _ | Repeat _ -> None

let acts_on_every_goal script = match called_method script with
  | Some {scope = Every_goal; _} -> true
  | Some {scope = Focused_goal; _} | None -> false

let refinement script = match called_method script with
  | Some spec -> spec.refinement
  | None -> Unnamed

let trace_modifier = function
  | Proof_script.Term range -> words (Source.slice (Proof_script.contents range)) = ["trace"]
  | Name _ | Fact _ | Bare_term _ | Modifier _ -> false

(* [definition] is the theory a script's names are read in, where it is not the
   theory it runs in: the script of a method macro names the facts and methods
   its own theory did, whatever the calling proof has labelled or declared, and
   runs against the rules and laws of the theory it is called in.  [context]
   are the facts that are the calling proof's context, which no method reads. *)
let start_invocation ?definition ?context ?steps ?(values = []) ?on_induction ~abbreviations ~max_steps ~extensions ~chained ~premises ?control ~observing ?on_occurrences theory state =
  (* Macro calls share the invocation's counter, including failed attempts:
     returning from a macro or trying another branch restores no steps. *)
  let steps = Option.value ~default:(ref 0) steps in
  let chained_values = chained and chained = Fact_value.theorems chained in
  let names = Option.value definition ~default:theory in
  let hygienic = Option.is_some definition in
  (* A macro's terms are read as its own theory reads them: none of the
     calling proof's abbreviations reach them. *)
  let reading_abbreviations = if hygienic then [] else abbreviations in
  let control = Search_control.resolve control in
  let environment = Theory.environment theory in
  (* A generic rule applied by hand meets its instances as the reasoner's do,
     and a dictionary its conclusion leaves open is the one class inference
     gives the goal's fixed variables, as the elaborator would insert. *)
  let dictionaries = Theory.dictionaries theory in
  let reasoner = Rules.with_dictionaries environment.reasoner dictionaries in
  (* The theory's simpset decides a comparison or an equality test of
     closed arithmetic over literals, and evaluates such arithmetic, before
     the numeral equations write it in successors, and reads a numeral as
     a successor where a function's own equation asks for one; a proof may
     cite each procedure by name, as [simp only: literal_comparison]. *)
  let theory_simplifier = Theory.simplifier theory ~control in
  let simplifier = Simp.with_control theory_simplifier control in
  (* As in Isabelle, a method sees its goal's premises and the facts chained
     into it, never the rest of the proof context. The facts the goals carry
     when the script starts are that context, but for the chained ones; a
     premise a method introduces later is new, so it is the goal's own. *)
  let chained_statements = List.map Kernel.conclusion chained @ premises in
  let context_facts = match context with
    | Some facts -> facts
    | None ->
        List.concat_map (fun (goal : Tactics.goal) ->
            List.filter_map (fun (_, th) ->
                if List.exists (Kernel.alpha_equal (Kernel.conclusion th)) chained_statements then None else Some th) goal.asl)
          (Proof_state.goals state) in
  (* The equations [compute] unfolds a constant by are those the imports of
     this theory make visible, as for every method the user invokes. *)
  let computation = Theory.computation theory ~simplifier in
  {theory; names; hygienic; abbreviations; reading_abbreviations; control; environment; dictionaries; reasoner;
   theory_simplifier; simplifier; computation; chained_values; values; on_induction; context_facts;
   context_fact = lazy (Theorem_identity.membership context_facts); premise_statements = premises;
   steps; max_steps; start_inner = Proof_state.start_beside state; extensions; on_occurrences; observing; observations = ref [];
   notes = ref []; reached = Hashtbl.create 16}

(* A parenthesised option, a word and a count such as [(work n)], is all a
   method macro may be given: its script's calls read it as their own. *)
let macro_option = function
  | Proof_script.Term range ->
      (match words (Source.slice (Proof_script.contents range)) with
       | [_; count] -> Option.is_some (int_of_string_opt count)
       | _ -> false)
  | Name _ | Fact _ | Bare_term _ | Modifier _ -> false

(* A macro's script with the options of its call added to each of its calls. *)
let rec with_options options (script : Proof_script.t) =
  let node : Proof_script.node = match script.node with
    | Call (name, arguments) -> Call (name, arguments @ options)
    | Then (first, second) -> Then (with_options options first, with_options options second)
    | Or_else (first, second) -> Or_else (with_options options first, with_options options second)
    | Try body -> Try (with_options options body)
    | Repeat body -> Repeat (with_options options body) in
  {script with node}

(* Each alternative [a | b] of a script, with whether a call of [b] ran. *)
let script_alternatives invocation script =
  let rec calls (script : Proof_script.t) = match script.node with
    | Call _ -> Hashtbl.mem invocation.reached (script.range.start, script.range.stop)
    | Then (left, right) | Or_else (left, right) -> calls left || calls right
    | Try body | Repeat body -> calls body in
  let rec walk (script : Proof_script.t) = match script.node with
    | Call _ -> []
    | Or_else (left, right) -> (script, calls right) :: walk left @ walk right
    | Then (left, right) -> walk left @ walk right
    | Try body | Repeat body -> walk body in
  walk script

let rec run ?definition ?context ?steps ?values ?on_induction ?(abbreviations = []) ?(finish = false) ?(max_steps = 10_000) ?(extensions = []) ?(chained = []) ?(premises = []) ?control ?observe ?on_occurrences ?on_alternatives theory state script =
  if max_steps < 1 then invalid_arg "proof method step limit must be positive";
  let invocation = start_invocation ?definition ?context ?steps ?values ?on_induction ~abbreviations ~max_steps ~extensions ~chained ~premises ?control
      ~observing:(Option.is_some observe) ?on_occurrences theory state in
  let report () = Option.iter (fun report -> List.iter report (List.rev !(invocation.observations))) observe in
  match
    let tactic = compile invocation ~facts:(Fact_value.theorems chained) script in
    let apply = if acts_on_every_goal script then Proof_state.apply_all else Proof_state.apply in
    let state = apply ~origin:script.range tactic state in
    (* As Isabelle's by, a terminal proof closes what is left by assumption. *)
    if finish then Proof_state.apply_all ~origin:script.range (try_ (assumption invocation)) state else state
  with
  | state ->
      report ();
      Option.iter (fun tell -> List.iter tell (script_alternatives invocation script)) on_alternatives;
      state
  | exception exn -> report (); raise exn

(* A method macro runs its script against this proof's own rules and laws,
   as if written where it is called, but reads the names in it as its own
   theory did.  The script is one more run of this function over the goal
   alone: it sees what this run sees, the context set aside and the facts
   chained into the call, and draws on what is left of this run's steps. *)
and macro_call ({theory; control; context_facts; premise_statements; abbreviations; steps; max_steps; start_inner; extensions; _} as invocation) ~facts range name arguments (macro : Theory.macro) =
  if not (List.for_all macro_option arguments) then
    raise (Elaboration (error Diagnostic.Proof_argument range
                          "a method macro takes no arguments, only options such as (work n), which it passes to the calls of its script"));
  let script = with_options arguments macro.macro_script in
  fun goal ->
    let inner = start_inner goal in
    let at_call (diagnostic : Diagnostic.t) = {diagnostic with primary = range;
                                              related = {Diagnostic.range = diagnostic.primary;
                                                         message = "in the method " ^ Ident.to_string name} :: diagnostic.related} in
    match run ~definition:macro.macro_definition ~context:context_facts ~steps ~abbreviations ~max_steps
            ~extensions ~chained:(List.map (chained_value invocation) facts) ~premises:premise_statements ~control theory inner script with
    | state -> Proof_state.refinement state
    | exception Elaboration diagnostic ->
        raise (Elaboration (at_call diagnostic))
    | exception Resource_limit (diagnostic, goals) ->
        raise (Resource_limit (at_call diagnostic, goals))
    | exception Diagnostic.Rejected ({code = Diagnostic.Internal_exception; _} as diagnostic) ->
        raise (Diagnostic.Rejected (at_call diagnostic))
    | exception Method_failure (diagnostic, _) ->
        let failed = alternatives diagnostic in
        let message = if List.length failed > 1 then "no alternative of the method " ^ Ident.to_string name ^ " applies"
          else Ident.to_string name ^ ": " ^ diagnostic.message in
        raise (Method_failure ({(error Diagnostic.Proof_failed range message) with causes = failed}, [goal]))

(* A method call's tactic, the mechanism it names, and the steps one call
   of it may take: the steps an ordinary declaration is allowed, and what
   its work option requests besides. A macro's calls are each allowed their
   own, and the macro call none beyond theirs. *)
and method_call ({names; extensions; _} as invocation) ~facts range name arguments =
  let allowed = Some (saturating_steps Search_control.default.max_steps
                        (Option.value ~default:0 (requested_work range name arguments))) in
  match builtin_call invocation ~facts range name arguments with
  | Some tactic -> Ident.to_string name, tactic, allowed
  | None ->
      let exists key =
        List.exists (fun (name, _) -> Ident.to_string name = key) extensions
        || Option.is_some (Theory.find_macro names (Ident.of_string key)) in
      let resolved = elaborate range (fun () -> Namespace.resolve (Theory.scope names) ~exists name) in
      match resolved with
      | None -> raise (Elaboration (error Diagnostic.Proof_unknown_method range ("unknown proof method " ^ Ident.to_string name)))
      | Some canonical ->
          match Theory.find_macro names canonical with
          | Some macro -> Ident.to_string canonical, macro_call invocation ~facts range name arguments macro, None
          | None ->
              let _, extension = List.find (fun (candidate, _) -> Ident.components candidate = Ident.components canonical) extensions in
              Ident.to_string canonical, (fun goal ->
                (* Anything but a term names a fact. *)
                let arguments = List.map (function[@warning "-4"]
                    | Proof_script.Term range | Bare_term range -> Term (read_term invocation goal range)
                    | argument -> Facts (named_fact invocation goal argument)) arguments in
                let tactic = elaborate range (fun () -> extension arguments) in
                (* An extension sees what a built-in method sees: the goal's
                   premises and the chained facts, not the whole context. *)
                let subgoals, justify = on_premises invocation tactic goal in
                (* An extension that discharges a goal must justify it: a
                   justification that refuses, or proves something else, is
                   the extension's fault, reported at its call. *)
                let fault reason =
                  raise (Diagnostic.Rejected (Diagnostic.error ~code:Diagnostic.Extension_execution ~phase:Diagnostic.Extension range
                                                (Printf.sprintf "method %s did not justify its refinement: %s" (Ident.to_string name) reason))) in
                subgoals, fun theorems ->
                  match justify theorems with
                  | exception Refusal.Refused {reason; _} -> fault reason
                  | theorem ->
                      match Tactics.finalisation_failure goal theorem with
                      | Some failure -> fault (Tactics.explain_finalisation_failure failure)
                      | None -> theorem), allowed

(* The chained facts go to the calls that meet the focused goal itself:
   both sides of [a | b] and the body of [try], but only the first of
   [a; b] and the first iteration of [repeat]. *)
and compile ({theory; steps; max_steps; observations; _} as invocation) ~facts (script : Proof_script.t) = match script.node with
  | Call (name, arguments) ->
      (* The modifier [(trace)] asks for this call's trace; it is no
         argument of the method itself. *)
      let requested = List.exists trace_modifier arguments in
      let arguments = List.filter (fun argument -> not (trace_modifier argument)) arguments in
      let mechanism, tactic, allowed = method_call invocation ~facts script.range name arguments in
      let label = Ident.to_string name in
      let location = Trace_location.of_range ~theory:(Theory.name invocation.names) script.range in
      let run goal =
        if Proof_trace.on () then
          (Proof_trace.use_printer (show invocation goal);
           Proof_trace.span Proof_trace.Method label ~detail:(fun () -> show invocation goal goal.w) ~location
            (fun () -> guarded invocation tactic goal))
        else guarded invocation tactic goal in
      let run = if requested then fun goal -> Proof_trace.local ~label ~location (fun () -> run goal) else run in
      (* One call that cannot finish spends its own allowance, not the
         theory's: the steps it is allowed are charged to the request as
         well, and once they are spent the call ends as the request's
         exhaustion would end it. *)
      let run = match allowed with
        | None -> run
        | Some steps -> fun goal -> match Search_control.limited ~steps (fun () -> run goal) with
          | Some result -> result
          | None ->
              Search_control.exceeded ~cause:Control_exception.Steps
                (Printf.sprintf "%s spent the %d steps one call of it may take" label steps) in
      let run = time_call invocation script.range label run in
      fun goal ->
        Hashtbl.replace invocation.reached (script.range.start, script.range.stop) ();
        Mechanism_usage.note mechanism;
        incr steps;
        if !steps > max_steps then raise (Resource_limit (exhausted script.range "proof method step limit exceeded", [goal]));
        let earlier = !(invocation.notes) in
        (* What this call's citations say, which may be why it failed. *)
        let noting diagnostic =
          let rec since notes = if notes == earlier then [] else match notes with
              | note :: rest -> note :: since rest
              | [] -> [] in
          match List.filter_map Lazy.force (List.rev (since !(invocation.notes))) with
          | [] -> diagnostic
          | notes -> {diagnostic with Diagnostic.message = diagnostic.Diagnostic.message ^ "; " ^ String.concat "; " (List.map fst notes);
                                      suggestions = diagnostic.suggestions @ List.filter_map snd notes} in
        (try
           let result = Proof_trace.source_scope Proof_trace.Method label ~location (fun () -> run goal) in
           record invocation script.range goal (Some (fst result));
           result
         with
         | Elaboration diagnostic -> raise (Elaboration (Proof_report.attach theory [goal] diagnostic))
         | Extension_error message -> raise (Elaboration
             (Proof_report.attach theory [goal] (Diagnostic.error ~code:Diagnostic.Extension_execution ~phase:Diagnostic.Extension script.range message)))
         | Refusal.Refused {origin = Fault; _} as fault ->
             (* A procedure's fault is no failure of the method either. *)
             record invocation script.range goal None;
             raise (Diagnostic.Rejected (Proof_report.attach theory [goal] (Diagnostic.internal_exception script.range fault)))
         | Refusal.Refused {reason = message; _} ->
             record invocation script.range goal None;
             raise (Method_failure (noting (error Diagnostic.Proof_failed script.range message), [goal]))
         | Search_control.Resource_limit {cause; message} ->
             (* What a source can do: the work options are the only way a
                proof's text raises its theory's step allowance. *)
             let message = match cause with
               | Control_exception.Steps ->
                   message ^ "; in a source theory, a method's work option, (work n), (limit n), \
                              (steps n) or (nodes n), raises its call's and the theory's step allowances by n; before raising it, repeat \
                              the step in graded_experiment with trace: true to see where the steps go, and prefer \
                              splitting the goal or citing fewer facts"
               | Control_exception.(Memory | Allowance) -> message in
             raise (Resource_limit (exhausted script.range message, [goal]))
         | Internal_error.Violated _ as fault ->
             (* A fault of the checker, such as a search whose proof the
                kernel refuses, is no failure of the method for an
                alternative to recover from: it ends the check, reported at
                the call that met it rather than at the whole declaration. *)
             raise (Diagnostic.Rejected (Proof_report.attach theory [goal] (Diagnostic.internal_exception script.range fault))))
  | Then (left, right) -> then_ (compile invocation ~facts left) (compile invocation ~facts:[] right)
  | Or_else (left, right) ->
      let left = compile invocation ~facts left and right = compile invocation ~facts right in
      fun goal ->
        let saved = !observations in
        (try left goal with Method_failure (first, _) ->
           observations := saved;
           (* Where every alternative fails, the last is what is reported,
              and the ones before it are what it was tried after. *)
           (try right goal with Method_failure (last, goals) ->
              raise (Method_failure ({last with causes = alternatives first @ last.causes}, goals))))
  | Try body ->
      let tactic = compile invocation ~facts body in
      fun goal ->
        let saved = !observations in
        (try guarded invocation tactic goal with Method_failure _ -> observations := saved; all_tac goal)
  | Repeat body ->
      let first = compile invocation ~facts body and later = compile invocation ~facts:[] body in
      (* Like | and try, repeat recovers from a method failure only. It also
         stops once an iteration makes no progress; that check is made on
         the iteration's result, so no other failure can end the loop. *)
      let rec iterate tactic goal =
        let saved = !observations in
        let next = match tactic goal with
          | result -> (try Some (changed (fun _ -> result) goal) with Refusal.Refused _ -> None)
          | exception Method_failure _ -> None in
        match next with
        | None -> observations := saved; all_tac goal
        | Some result -> then_ (fun _ -> result) (iterate later) goal in
      iterate first

let execute ?abbreviations ?finish ?max_steps ?extensions ?chained ?values ?on_induction ?premises ?control ?observe ?on_occurrences ?on_alternatives theory state script =
  match run ?values ?on_induction ?abbreviations ?finish ?max_steps ?extensions ?chained ?premises ?control ?observe ?on_occurrences ?on_alternatives theory state script with
  | state -> Ok state
  | exception Elaboration diagnostic -> Error (Proof_report.attach theory (Proof_state.goals state) diagnostic)
  | exception (Method_failure (diagnostic, goals) | Resource_limit (diagnostic, goals)) ->
      Error (Proof_report.attach theory (if goals = [] then Proof_state.goals state else goals) diagnostic)
  | exception Refusal.Refused {reason = message; _} ->
      Error (Proof_report.attach theory (Proof_state.goals state) (error Diagnostic.Proof_failed script.range message))

let check_macro ?(extensions = []) ?on_occurrences theory name script =
  let exists key =
    List.exists (fun (name, _) -> Ident.to_string name = key) extensions
    || Option.is_some (Theory.find_macro theory (Ident.of_string key)) in
  let refuse code range message = raise (Elaboration (error code range message)) in
  let resolve site name =
    let found = Theory.resolve_fact theory name in
    Option.iter (fun (fact : Theory.fact) -> Option.iter (fun report ->
        report [{Parser.range = site; kind = Fact (Ident.to_string fact.name)}]) on_occurrences) found;
    found in
  let rec fact ?(section = false) (reference : Fact_expression.t) =
    if Option.is_some reference.literal then
      refuse Diagnostic.Proof_macro_literal reference.range
        "a method macro cannot cite a fact by its statement: ‹…› names a fact of the calling proof, which the macro cannot see";
    (* A simplifier section may cite a procedure as it cites a fact. *)
    let procedure = section && reference.transformations = [] && Option.is_none reference.index
                    && Option.is_some (Theory.resolve_procedure theory reference.name) in
    if not procedure && Option.is_none (resolve reference.site reference.name) then
      refuse Diagnostic.Fact_unknown reference.range (Theory.unknown_fact theory reference.name);
    List.iter (function
        | Fact_expression.With references | Simplified references -> List.iter (fun reference -> fact reference) references
        | Of _ | Where _ | Case_names _ | Symmetric -> ()) reference.transformations in
  let rec walk (script : Proof_script.t) = match script.node with
    | Call (callee, arguments) ->
        let builtin = match Ident.components callee with [word] -> List.mem_assoc word documentation | _ -> false in
        if not builtin && Option.is_none (Namespace.resolve (Theory.scope theory) ~exists callee) then
          refuse Diagnostic.Proof_unknown_method script.range
            (if Ident.basename callee = Ident.basename name then
               "the method " ^ Ident.to_string callee ^ " is not declared until its script ends, so it cannot call itself"
             else "unknown proof method " ^ Ident.to_string callee);
        List.iter (function
            | Proof_script.Modifier modifier ->
                fact ~section:true (fst modifier.facts); List.iter (fact ~section:true) (snd modifier.facts)
            | Name (fact_name, range) when List.mem (Ident.to_string callee) ["rule"; "erule"; "drule"; "exact"] ->
                if Option.is_none (resolve range fact_name) then
                  refuse Diagnostic.Fact_unknown range (Theory.unknown_fact theory fact_name)
            | Fact reference -> fact reference
            | Name _ | Term _ | Bare_term _ -> ()) arguments
    | Then (left, right) | Or_else (left, right) -> walk left; walk right
    | Try body | Repeat body -> walk body in
  match walk script with
  | () -> Ok ()
  | exception Elaboration diagnostic -> Error diagnostic

let prove ?max_steps ?extensions ?control theory goal script =
  let control = Search_control.resolve control in
  match execute ?max_steps ?extensions ~control theory (Proof_state.start (Theory.signature theory) goal) script with
  | Error diagnostic -> Error diagnostic
  | Ok state -> Diagnostic.protect ~code:Diagnostic.Proof_incomplete ~phase:Diagnostic.Proof script.range
      (fun () ->
          Search_control.poll control;
          let theorem = match Proof_state.finish state with
            | Ok theorem -> theorem
            | Error Proof_state.Unsolved -> Refusal.refuse Proof_state.unsolved
            | Error (Proof_state.Unjustified {origin; reason}) ->
                raise (Diagnostic.Rejected (error Diagnostic.Proof_incomplete (Option.value origin ~default:script.range) reason)) in
          Search_control.poll control;
          theorem)
