[@@@warning "+4"]

(** Induction, coinduction and case-split requests, and the checked
    principles a type publishes for them. *)

type request = Rule of { principle : Proof_script.argument; predicates : Source.range list } | Parameter of {
  parameters : string list;
  arbitrary : string list;
  principle : Proof_script.argument option;
}

let request arguments =
  let name = function
    | Proof_script.Name (name, _) when List.length (Ident.components name) = 1 -> Ident.basename name
    | Proof_script.Name _ | Fact _ | Term _ | Bare_term _ | Modifier _ ->
        Refusal.refuse "induct: expected simple parameter names" in
  let keyword = function
    | Proof_script.Name (word, _) -> List.mem (Ident.to_string word) ["using"; "rule"; "arbitrary"]
    | Fact _ | Term _ | Bare_term _ | Modifier _ -> false in
  let rec clauses arbitrary principle = function
    | [] -> arbitrary, principle
    | Proof_script.Name (word, _) :: fact :: rest when List.mem (Ident.to_string word) ["using"; "rule"] ->
        if Option.is_some principle then Refusal.refuse "induct: more than one using clause";
        clauses arbitrary (Some fact) rest
    | Proof_script.Name (word, _) :: rest when Ident.to_string word = "arbitrary" ->
        if arbitrary <> [] then Refusal.refuse "induct: more than one arbitrary clause";
        let rec parameters acc = function
          | Proof_script.Name (word, _) :: _ as rest when List.mem (Ident.to_string word) ["using"; "rule"] -> List.rev acc, rest
          | (Proof_script.Name _ | Fact _ | Term _ | Bare_term _ | Modifier _ as argument) :: rest ->
              parameters (name argument :: acc) rest
          | [] -> List.rev acc, [] in
        let arbitrary, rest = parameters [] rest in
        if arbitrary = [] then Refusal.refuse "induct: arbitrary requires at least one parameter";
        clauses arbitrary principle rest
    | (Proof_script.Name _ | Fact _ | Term _ | Bare_term _ | Modifier _) :: _ ->
        Refusal.refuse "induct: expected induct parameters [arbitrary names] [rule fact]" in
  match arguments with
  | Proof_script.Name (word, _) :: principle :: rest
      when Ident.to_string word = "rule"
           && (match principle with
               | Proof_script.Name (name, _) -> not (List.mem (Ident.to_string name) ["using"; "arbitrary"])
               | Fact _ | Term _ | Bare_term _ | Modifier _ -> true) ->
      let predicates = match rest with
        | [] -> []
        | Proof_script.Name (taking, _) :: predicates when Ident.to_string taking = "taking" && predicates <> [] ->
            List.map (function
                | Proof_script.Term range -> range
                | Name _ | Fact _ | Bare_term _ | Modifier _ ->
                    Refusal.refuse "induct: taking expects parenthesised predicate terms") predicates
        | (Proof_script.Name _ | Fact _ | Term _ | Bare_term _ | Modifier _) :: _ ->
            Refusal.refuse "induct: expected induct rule: fact [taking (predicate) ...]" in
      Rule {principle; predicates}
  | first :: _ when not (keyword first) ->
      let rec leading acc = function
        | argument :: rest when not (keyword argument) -> leading (name argument :: acc) rest
        | rest -> List.rev acc, rest in
      let parameters, rest = leading [] arguments in
      let arbitrary, principle = clauses [] None rest in
      let names = parameters @ arbitrary in
      if List.length names <> List.length (List.sort_uniq String.compare names) then
        Refusal.refuse "induct: the induction and arbitrary parameters must be distinct";
      if List.length parameters > 1 && Option.is_none principle then
        Refusal.refuse "induct: induction on several parameters needs a rule, such as a function's induct";
      Parameter {parameters; arbitrary; principle}
  | [] | (Proof_script.Name _ | Fact _ | Term _ | Bare_term _ | Modifier _) :: _ ->
      Refusal.refuse "induct: a parameter is required"

(* A rule with a class context, such as the induction rule of a function
   with a class constraint or of a relation declared with a class context,
   quantifies the class's dictionaries before its predicates. Once [typed]
   has given the rule the types it takes at the goal, the dictionaries are
   the ones the goal's fixed variables give, as for a fact chained into the
   goal, and the rule's cases are named on what remains: its predicates
   lead, as case metadata expects. *)
let resolved_dictionaries theory (goal : Tactics.goal) ~typed (value : Fact_value.t) =
  let syntax = Theory.syntax theory in
  let quantified, _ = Syntax.strip_forall (Kernel.conclusion value.theorem) in
  let dictionary v = Option.is_some (Dictionary.class_of syntax (Kernel.type_of v)) in
  if not (List.exists dictionary quantified) then value else
  let theorem = typed (List.find_opt (fun v -> not (dictionary v)) quantified) in
  let dictionaries = Simp.dictionaries (Theory.fact_simplifier theory) in
  let theorem = Proof_facts.resolve_dictionaries ~syntax ~fixed:goal.ctx ~dictionaries theorem in
  let plain = Fact_value.make theorem in
  match Fact_value.case_names value with
  | Some names -> (try Fact_value.name_cases names plain with Refusal.Refused _ -> plain)
  | None -> plain

(* An induction principle as it is naturally stated, its premises curried
   and its predicate applied to parameters of its own, quantified with the
   predicate or within the conclusion,

     ∀P x₁ … xₙ. A₁ ⇒ … ⇒ Aₖ ⇒ P x₁ … xₙ   or   ∀P. A₁ ⇒ … ⇒ Aₖ ⇒ ∀x₁ … xₙ. P x₁ … xₙ,

   in the form parameter induction instantiates, as a datatype's induct is
   stated: ∀P. A₁ ∧ … ∧ Aₖ ⇒ ∀x₁ … xₙ. P x₁ … xₙ, each Aᵢ a case. The
   parameters must be distinct and occur in no premise. Any other theorem,
   that form included, is returned as it is. *)
let parameter_form principle =
  let open Kernel in
  let quantified, body = Syntax.strip_forall (conclusion principle) in
  let premises, consequent = Syntax.strip_implications body in
  let inner, core = Syntax.strip_forall consequent in
  let predicate, arguments = Syntax.strip_applications core in
  let parameter argument = match argument with
    | Variable _ -> Syntax.term_member argument (quantified @ inner) && not (Kernel.alpha_equal argument predicate)
    | Constant _ | Application _ | Abstraction _ -> false in
  let stated = premises <> [] && arguments <> [] && Syntax.term_member predicate quantified
    && List.for_all parameter arguments
    && List.length (List.sort_uniq alpha_compare arguments) = List.length arguments
    && List.for_all (fun v -> Syntax.term_member v arguments) inner
    && not (List.exists (fun argument -> List.exists (is_free_in argument) premises) arguments) in
  let canonical = match premises with
    | [_] -> List.length inner = List.length arguments && List.for_all2 Kernel.alpha_equal inner arguments
    | _ -> false in
  if not stated || canonical then principle
  else
    let outer, opened = Logic.specialise_all_variables [] principle in
    let premises, _ = Syntax.strip_implications (conclusion opened) in
    let cases = Syntax.make_conjunctions premises in
    let concluded = List.fold_left Logic.modus_ponens opened
        (Logic.conj_parts (List.length premises) (Conversion.assumption cases)) in
    let _, core = Logic.specialise_all_variables outer concluded in
    let _, arguments = Syntax.strip_applications (conclusion core) in
    Logic.generalise_list arguments core |> Logic.discharge cases
    |> Logic.generalise_list (List.filter (fun v -> not (Syntax.term_member v arguments)) outer)

(* A parameter's rule takes the types of the named parameters. *)
let at_dictionaries theory (goal : Tactics.goal) parameters (value : Fact_value.t) =
  resolved_dictionaries theory goal value ~typed:(function
    | None -> value.theorem
    | Some predicate ->
        let binders, _ = Syntax.strip_forall goal.w in
        let types = List.map (fun name ->
            match List.find_opt (fun v -> fst (Syntax.destruct_variable v) = name) (binders @ goal.ctx) with
            | Some v -> Kernel.type_of v
            | None -> Refusal.refuse ("induct: no parameter named " ^ name)) parameters in
        let expected = List.fold_right (fun ty result -> Syntax.make_function_type (ty, result)) types Kernel.prop_type in
        (try Kernel.instantiate_type_variables (Syntax.type_match (Kernel.type_of predicate) expected []) value.theorem
         with Refusal.Refused _ -> value.theorem))

(* A relation's rule takes the types its conclusion has in the goal, which
   the instantiated rule concludes; a rule whose conclusion does not match
   is left at its own types for the tactic to report. *)
let rule_at_dictionaries theory (goal : Tactics.goal) (value : Fact_value.t) =
  resolved_dictionaries theory goal value ~typed:(fun _ ->
    try
      let principle = Rewrite.types_apart_from (goal.w :: goal.ctx) value.theorem in
      let _, body = Logic.specialise_all_variables (goal.ctx @ Kernel.free_variables goal.w) principle in
      let _, conclusion = Syntax.destruct_implication (Kernel.conclusion body) in
      let protected = goal.ctx @ Kernel.context principle @ Kernel.free_variables_of_list (Kernel.hypotheses principle) in
      let _, types = Dictionary_matching.higher_match
          ~fixed:(Rewrite.hypothesis_types principle) protected conclusion goal.w in
      Kernel.instantiate_type_variables types principle
    with Refusal.Refused _ -> value.theorem)

type relation_rule = {
  theorem : Kernel.thm;
  major : Kernel.thm;
  predicate_arguments : Kernel.term list;
  arguments : Kernel.term list;
}

(* A relation statement, a chained fact's or the goal's own premise,
   determines a rule's types, dictionaries and declared parameters before
   its predicate is inferred. Only the rule is instantiated: the statement
   and its dependencies remain fixed. The result is the rule quantified over
   its predicate alone, with the relation's arguments in the statement as
   the predicate takes them and as the rule's own variables are bound. *)
let relation_instance principle (goal : Tactics.goal) statement =
  let open Kernel in
  let open Syntax in
  let terms = statement :: goal.w :: goal.ctx in
  let principle = Rewrite.types_apart_from terms principle in
  let avoid = goal.ctx @ free_variables goal.w @ free_variables statement in
  let parameters,body = Logic.specialise_all_variables avoid principle in
  let variables,conclusion = Logic.specialise_all_variables (parameters @ avoid) (Logic.undischarge body) in
  let relation,result = destruct_implication (Kernel.conclusion conclusion) in
  let predicate,predicate_arguments = strip_applications result in
  if not (term_member predicate parameters)
     || List.length predicate_arguments <> List.length variables
     || not (List.for_all (fun argument -> term_member argument variables) predicate_arguments) then
    Refusal.refuse "induct: the rule is not an induction principle for one relation";
  let protected = context principle @ free_variables_of_list (hypotheses principle) @ free_variables (Kernel.conclusion principle) in
  let bindings,types = Dictionary_matching.higher_match
      ~fixed:(Rewrite.hypothesis_types principle) protected relation statement in
  let apply term = substitute bindings (instantiate types term) in
  let instantiated variable = Syntax.replaces bindings (instantiate types variable) in
  let fixed = List.filter (fun parameter -> not (term_equal parameter predicate)) parameters in
  if not (List.for_all instantiated (fixed @ variables)) then
    Refusal.refuse "induct: the chained fact leaves rule parameters undetermined; instantiate them explicitly";
  let fixed_bindings = List.filter (fun (_,variable) ->
      List.exists (fun parameter -> term_equal (Kernel.var_term variable) (instantiate types parameter)) fixed) bindings in
  let theorem = Conversion.instantiate_substitution (fixed_bindings,types) body
      |> Logic.generalise (instantiate types predicate) in
  theorem, List.map apply predicate_arguments, List.map apply variables

let relation_rule principle goal major =
  let theorem, predicate_arguments, arguments = relation_instance principle goal (Kernel.conclusion major) in
  {theorem; major; predicate_arguments; arguments}

(* The explicit relation-goal form [∀x₁ … xₙ. R a₁ … aₖ t₁ … tₘ ⇒ C]. *)
let relation_goal (goal : Tactics.goal) =
  let variables, body = Syntax.strip_forall goal.w in
  if variables <> [] && Syntax.is_implication body then Some (variables, body) else None

(* Whether the goal is in the explicit relation-goal form for [principle]:
   its premise is the rule's relation, whose varying arguments are exactly
   the goal's binders, in order. A goal that quantifies other variables, or
   whose premise is another statement, as [∀other. R x other ⇒ y = other]
   with [x] fixed is, is a property of a chained relation fact instead. *)
let relation_goal_form principle goal =
  match relation_goal goal with
  | None -> false
  | Some (variables, body) ->
      match relation_instance principle goal (fst (Syntax.destruct_implication body)) with
      | _, arguments, _ -> List.equal Kernel.alpha_equal arguments variables
      | exception Refusal.Refused _ -> false

let supplied_relation principle goal facts =
  (* Preserve the explicit relation-goal form even when unrelated facts are
     chained into the proof. *)
  if relation_goal_form principle goal then None else
  List.find_map (fun major ->
      try Some (relation_rule principle goal major) with Refusal.Refused _ -> None) facts

(* In the explicit relation-goal form the goal's premise determines the
   rule's types, dictionaries and declared parameters, as a chained relation
   fact does, so that the rule's predicate leads. Its arguments are the
   goal's own binders, renamed apart from the context; a parameter the
   premise gives in terms of them varies with the goal and is refused. A
   rule that quantifies only its predicate is unchanged, as is one that is
   not a principle for one relation, such as a mutual one. *)
let goal_relation principle (goal : Tactics.goal) =
  let quantified, _ = Syntax.strip_forall (Kernel.conclusion principle) in
  match relation_goal goal with
  | None -> None
  | Some _ when List.length quantified < 2 -> None
  | Some (variables, body) ->
      let _, renaming = List.fold_left (fun (avoid, renaming) variable ->
          let fresh = Tactics.readable_variant avoid variable in
          fresh :: avoid, (fresh, Kernel.to_variable variable) :: renaming)
          (goal.ctx @ Kernel.free_variables goal.w, []) variables in
      let premise, _ = Syntax.destruct_implication (Kernel.substitute renaming body) in
      match relation_instance principle goal premise with
      | theorem, _, _ ->
          if List.exists (fun (variable, _) -> Kernel.is_free_in variable (Kernel.conclusion theorem)) renaming then
            Refusal.refuse "induct: the goal quantifies a parameter of the rule's relation; fix it in the statement or instantiate the rule explicitly";
          Some theorem
      | exception Refusal.Refused _ -> None

let principle_value ?(facts = []) ~resolve theory request goal =
  let explicit fact : Fact_value.t = match resolve fact with
    | [theorem] -> theorem | _ -> Refusal.refuse "induct: expected exactly one induction theorem" in
  match request with
  | Rule request ->
      let value = explicit request.principle in
      let named theorem =
        let plain = Fact_value.make theorem in
        match Fact_value.case_names value with
        | Some names -> (try Fact_value.name_cases names plain with Refusal.Refused _ -> plain)
        | None -> plain in
      (match if request.predicates <> [] then None else supplied_relation value.theorem goal facts with
       | Some application -> named application.theorem
       | None ->
           match goal_relation value.theorem goal with
           | Some theorem -> named theorem
           | None -> rule_at_dictionaries theory goal value)
  | Parameter request ->
      let variables, _ = Syntax.strip_forall goal.Tactics.w in
      let find name = match List.find_opt (fun v -> fst (Syntax.destruct_variable v) = name) (variables @ goal.ctx) with
        | Some variable -> variable
        | None -> Refusal.refuse ("induct: no parameter named " ^ name) in
      let variable = match request.parameters with
        | name :: _ -> find name
        | [] -> Refusal.refuse "induct: no parameter is named" in
      List.iter (fun name -> ignore (find name)) request.parameters;
      match request.principle with
      | Some fact ->
          let value = explicit fact in
          let theorem = parameter_form value.theorem in
          at_dictionaries theory goal request.parameters (if theorem == value.theorem then value else Fact_value.make theorem)
      | None ->
          let type_name = match Kernel.type_of variable with
            | Kernel.Type_application ({name; _}, _, _) -> name
            | Kernel.Type_variable _ -> Refusal.refuse "induct: a type variable has no default induction principle; supply using fact" in
          let principle = Ident.of_string (type_name ^ ".induct") in
          match Theory.find_fact theory principle with
          | Some {values = [value]; _} -> value
          | Some {values; _} ->
              Refusal.refuse (Printf.sprintf "induct: %s has %d values, not one principle; supply using fact"
                          (Ident.to_string principle) (List.length values))
          | None ->
              Refusal.refuse ("induct: no induction principle for " ^ type_name ^ Theory.hidden_note theory principle
                        ^ "; supply using fact")

(* The case rule for a value: for a proposition [p], [p ∨ ¬p], from its
   decidability where that can be shown; otherwise, for a goal stable by its
   shape ({!Schemas.stable}), assumed and discharged by
   {!Schemas.stable_cases} at the grade of the branches, and for any other
   goal by excluded middle, at the classical grade; for any other value the
   case theorem its type publishes under [type_name.cases], found exactly as
   {!principle_value} finds [type_name.induct]. *)
let name_of v = fst (Syntax.destruct_variable v)

(* A decidability predicate is read off an elimination rule of the form
   [∀p q. d p ⇒ (p ⇒ q) ⇒ (¬p ⇒ q) ⇒ q], as the library's [decidable_elim]
   is, with [d] closed, [p] a proposition and [q] the conclusion. *)
let decision rule =
  let variables, body = Syntax.strip_forall (Kernel.conclusion rule) in
  let bound v = List.exists (Kernel.alpha_equal v) variables in
  match Syntax.as_implication body with
  | Some (Kernel.Application (d, v, _), rest) when Kernel.free_variables d = [] && bound v
                                   && Kernel.type_equal (Kernel.type_of v) Kernel.prop_type ->
      let positive, rest = Syntax.destruct_implication rest in
      let negative, q = Syntax.destruct_implication rest in
      if bound q && Kernel.alpha_equal positive (Syntax.make_implication (v, q)) && Kernel.alpha_equal negative (Syntax.make_implication (Syntax.make_negation v, q))
      then Some (d, v, q, variables) else None
  | Some ((Kernel.Variable _ | Constant _ | Application _ | Abstraction _), _) | None -> None

(* [d t], by a decision the simpset states outright, by the simplifier,
   or backwards by a theorem concluding [d u] for
   [u] matching [t], whose premises are decisions in turn, as
   [and_decidable] is, and whose other variables are dictionaries, as
   [equality_decidable]'s [eq] dictionary is, resolved at their classes
   over the variables of [scope]. The theorems concluding [d u] are
   [concluding_theorems d] ({!Theory.support_concluding}). A theorem beyond
   the goal's [bound] is not used, nor a rewrite the simplifier would make
   with one. *)
let shown ~(environment : Environment.snapshot) ~simplifier ~scope ~bound concluding_theorems d =
  let dictionaries = Simp.dictionaries simplifier in
  let concluding th =
    let _, body = Syntax.strip_forall (Kernel.conclusion th) in
    match snd (Syntax.strip_implications body) with
    | Kernel.Application (head, _, _) -> Kernel.alpha_equal head d && World.leq (Tactics.support th) bound
    | Kernel.Variable _ | Constant _ | Abstraction _ -> false in
  (* The simpset's unconditional rules [⊢ d u = ⊤], read as the facts
     [⊢ d u]: a decision the simpset states outright, as [less_decidable]
     states that of [x < y], is matched at the claim itself, before the
     simplifier would first simplify the proposition inside it, unfolding
     the numeral of [n < 0x800] into its successors. *)
  let stated = match d with
    | Kernel.Constant ({name; _}, _) ->
        List.filter_map (fun th ->
            if Kernel.hypotheses th <> [] then None
            else match Syntax.as_equation (Kernel.conclusion th) with
              | Some (_, right) when Kernel.alpha_equal right Syntax.truth_term -> Some (Logic.from_equals_truth th)
              | Some _ -> None
              | None -> None) (Simp.rules_for simplifier name)
    | Kernel.Variable _ | Kernel.Application _ | Kernel.Abstraction _ -> [] in
  let stated = List.filter concluding stated in
  let rules = Seq.memoize (Seq.filter (fun th -> World.leq (Tactics.support th) bound) (concluding_theorems d)) in
  let resolve v =
    let ty = Kernel.type_of v in
    match Dictionary.class_of environment.syntax ty with
    | None -> None
    | Some _ -> match Dictionary.resolve environment.syntax ~scope ty with
      | Ok dictionary -> Some (dictionary, Kernel.to_variable v)
      | Error _ -> None in
  let rec prove depth claim =
    let by rules () = Seq.find_map (fun rule -> try apply depth rule claim with Refusal.Refused _ -> None) rules in
    let simplified () =
      try
        let th = Simp.simp_conversion simplifier claim in
        if Kernel.alpha_equal (Syntax.right_side (Kernel.conclusion th)) Syntax.truth_term then Some (Logic.from_equals_truth th) else None
      with Refusal.Refused _ -> None in
    let backwards () = if depth >= 8 then None else by rules () in
    List.find_map (fun attempt -> attempt ()) [ by (List.to_seq stated); simplified; backwards ]
  and apply depth rule claim =
    let rule = Rewrite.types_apart_from [claim] rule in
    let own, th = Logic.specialise_all_variables [claim] rule in
    let premises, conclusion = Syntax.strip_implications (Kernel.conclusion th) in
    let terms, types = Dictionary_matching.term_match ~fixed:(Rewrite.hypothesis_types th) ~dictionaries
        (Kernel.free_variables_of_list (Kernel.hypotheses th)) conclusion claim in
    let th = Conversion.instantiate_substitution (terms, types) th in
    let own = List.map (Kernel.instantiate types) own in
    let unmatched = List.filter (fun v ->
        not (List.exists (fun (_, w) -> Kernel.alpha_equal v (Kernel.instantiate types (Kernel.var_term w))) terms)) own in
    let resolved = List.map resolve unmatched in
    if List.mem None resolved then None else
    let th = Conversion.instantiate_theorem (List.filter_map Fun.id resolved) th in
    let premises, _ = Syntax.strip_n_implications (List.length premises) (Kernel.conclusion th) in
    let proofs = List.map (prove (depth + 1)) premises in
    let rec all_proved = function
      | [] -> Some []
      | Some proof :: rest -> Option.map (List.cons proof) (all_proved rest)
      | None :: _ -> None in
    Option.map (fun proofs ->
        Rewrite.dictionaries_bridge dictionaries claim (List.fold_left Logic.modus_ponens th proofs))
      (all_proved proofs) in
  prove 0

(* [p ∨ ¬p] from a decision of [p], at the grade of the rules that decide
   it. Deciding [p] is the method's own side condition, as choosing a
   principle is for [induct], so it may consult the whole loaded ancestry
   ({!Theory.support_concluding}) where what is imported does not decide
   [p]. *)
let decided ~control ~scope ~bound theory p =
  let target = Syntax.make_disjunction (p, Syntax.make_negation p) in
  let attempt ((environment : Environment.snapshot), concluding) =
    let simplifier = Simp.with_bound (Simp.with_control environment.simplifier control) bound in
    List.find_map (fun rule ->
        match decision rule with
        | Some (d, v, q, variables) when World.leq (Tactics.support rule) bound ->
          begin
            try
              match shown ~environment ~simplifier ~scope ~bound concluding d (Kernel.make_application (d, p)) with
              | None -> None
              | Some th ->
                  let instance = Logic.specialise_list (List.map (fun x ->
                      if Kernel.alpha_equal x v then p else if Kernel.alpha_equal x q then target else x) variables) rule in
                  let left = Logic.discharge p (Logic.left_disjunction (Conversion.assumption p) (Syntax.make_negation p)) in
                  let right = Logic.discharge (Syntax.make_negation p) (Logic.right_disjunction p (Conversion.assumption (Syntax.make_negation p))) in
                  let result = Logic.modus_ponens (Logic.modus_ponens (Logic.modus_ponens instance th) left) right in
                  if Kernel.alpha_equal (Kernel.conclusion result) target then Some result else None
            with Refusal.Refused _ -> None
          end
        | _ -> None) (Rules.elim_rules environment.reasoner) in
  match attempt (Theory.environment theory, fun _ -> Seq.empty) with
  | Some _ as result -> result
  | None -> attempt (Theory.support_concluding theory)

let case_rule ~control ~scope ~bound theory value =
  if Kernel.type_equal (Kernel.type_of value) Kernel.prop_type then
    let split = match decided ~control ~scope ~bound theory value with
      | Some decision -> snd (Proof_cases.cases ~control decision)
      | None ->
          let excluded = Syntax.make_disjunction (value, Syntax.make_negation value) in
          fun (goal : Tactics.goal) ->
            match Schemas.stable goal.w with
            | Some restored ->
                let goals, rebuild = snd (Proof_cases.cases ~control (Conversion.assumption excluded)) goal in
                goals, fun proofs -> Schemas.stable_cases value restored (rebuild proofs)
            | None -> snd (Proof_cases.cases ~control (Schemas.lem value)) goal in
    ["True"; "False"], split
  else
    let type_name = match Kernel.type_of value with
      | Kernel.Type_application ({name; _}, _, _) -> name
      | Kernel.Type_variable _ -> Refusal.refuse "cases: the term's type is a type variable, which has no case theorem" in
    let rule = Ident.of_string (type_name ^ ".cases") in
    match Theory.find_fact theory rule with
    | Some {theorems = [theorem]; _} -> Proof_cases.cases ~control (Logic.specialise_matching value theorem)
    | Some {theorems; _} ->
        Refusal.refuse (Printf.sprintf "cases: %s has %d theorems, not one case theorem"
                    (Ident.to_string rule) (List.length theorems))
    | None -> Refusal.refuse ("cases: no case theorem for " ^ type_name ^ Theory.hidden_note theory rule)

let case_split ~control ~term theory arguments (goal : Tactics.goal) =
  let range, name = match arguments with
    | [Proof_script.Name (name, range)] ->
        range, (match Ident.components name with [name] -> Some name | _ -> None)
    | [Proof_script.Term range] | [Bare_term range] -> range, None
    | [] | _ :: _ :: _ | [Fact _ | Modifier _] ->
        Refusal.refuse "cases: expected one term; parenthesise a compound expression" in
  (* A case analysis may name a parameter the goal still quantifies. The
     binders up to it are introduced first; the named one keeps its name, and
     those before it are renamed only as far as they must be. *)
  let quantified = match name with
    | Some name when not (List.exists (fun v -> fst (Syntax.destruct_variable v) = name) goal.ctx) ->
        let binders, _ = Syntax.strip_forall goal.w in
        let rec prefix before = function
          | [] -> None
          | v :: _ when fst (Syntax.destruct_variable v) = name -> Some (List.rev before, v)
          | v :: rest -> prefix (v :: before) rest in
        prefix [] binders
    | _ -> None in
  (* Read a compound expression once with the available statement parameters
     in scope. Only its free variables determine which prefix must be opened;
     a term mentioning already-fixed variables must leave unrelated binders
     alone. Existing fixed names take precedence, as for bare parameters. *)
  let compound = match name with
    | Some _ -> None
    | None ->
        let binders, _ = Syntax.strip_forall goal.w in
        let reserved = List.map (fun v -> fst (Syntax.destruct_variable v)) goal.ctx in
        let _, eligible = List.fold_left (fun (reserved, eligible) (index, binder) ->
            Search_control.step control;
            let name = fst (Syntax.destruct_variable binder) in
            if List.mem name reserved then reserved, eligible
            else name :: reserved, (index, binder) :: eligible)
            (reserved, []) (List.mapi (fun index binder -> index, binder) binders) in
        let eligible = List.rev eligible in
        let value = term {goal with ctx = goal.ctx @ List.map snd eligible} range in
        let free = Kernel.free_variables value in
        let needed = List.filter (fun (_, binder) -> Syntax.term_member binder free) eligible in
        let prefix = match List.rev needed with
          | [] -> []
          | (last, _) :: _ -> List.filteri (fun index _ -> index <= last) binders in
        Some (value, eligible, prefix) in
  let introduction, parameter, replacement = match quantified, compound with
    | None, Some (value, eligible, prefix) ->
        let used = goal.ctx @ Kernel.free_variables goal.w
          @ Tactics.assumption_frees goal.asl
          @ List.filter (fun v -> not (List.exists (fun (_, binder) -> Kernel.term_equal binder v) eligible))
              (Kernel.free_variables value) in
        let _, introduction, replacements = List.fold_left (fun (avoid, tactic, replacements) (index, binder) ->
            Search_control.step control;
            let fresh = Tactics.readable_variant avoid binder in
            let replacements = if List.exists (fun (at, _) -> at = index) eligible then
                (fresh, Kernel.to_variable binder) :: replacements else replacements in
            fresh :: avoid, Tactics.then_ tactic (Tactics.x_gen_tac fresh), replacements)
            (used, Tactics.all_tac, []) (List.mapi (fun index binder -> index, binder) prefix) in
        introduction, None, Some (Kernel.substitute replacements value)
    | None, None -> Tactics.all_tac, None, None
    | Some (before, v), _ ->
        let used = goal.ctx @ Kernel.free_variables goal.w
          @ Tactics.assumption_frees goal.asl in
        let v = if List.exists (fun u -> fst (Syntax.destruct_variable u) = name_of v) used then Tactics.readable_variant used v else v in
        let _, introduction = List.fold_left (fun (avoid, tactic) binder ->
            let fresh = Tactics.readable_variant avoid binder in
            fresh :: avoid, Tactics.then_ tactic (Tactics.x_gen_tac fresh)) (v :: used, Tactics.all_tac) before in
        Tactics.then_ introduction (Tactics.x_gen_tac v), Some v, None in
  match introduction goal with
  | [inner], justify ->
      let value = match parameter, replacement with
        | Some v, _ -> v | None, Some value -> value | None, None -> term inner range in
      let scope = List.map Syntax.destruct_variable inner.Tactics.ctx in
      let names, split = case_rule ~control ~scope ~bound:inner.bound theory value in
      let goals, rebuild = split inner in
      names, (goals, fun proofs -> justify [rebuild proofs])
  | _ -> Refusal.refuse "cases: introducing the named parameter must leave one goal"

let predicate_count = function
  | Rule {predicates = _ :: _ as predicates; _} -> List.length predicates
  | Rule {predicates = []; _} | Parameter _ -> 1

(* Instantiate a principle [∀P. premise ⇒ ∀x₁ … xₙ. P x₁ … xₙ] at the goal's
   first [n] parameters, and at the dictionaries the goal gives. *)
let induction ~syntax principle (goal : Tactics.goal) =
  let quantified, _ = Syntax.strip_forall (Kernel.conclusion principle) in
  let dictionary v = Option.is_some (Dictionary.class_of syntax (Kernel.type_of v)) in
  let predicate = match List.find_opt (fun v -> not (dictionary v)) quantified with
    | Some predicate -> predicate
    | None -> Refusal.refuse "induct: the principle does not quantify a predicate" in
  let rec arity ty = match Syntax.as_function_type ty with
    | Some (_, result) -> 1 + arity result
    | None -> 0 in
  let count = arity (Kernel.type_of predicate) in
  let rec binders count term =
    if count = 0 then [], term else
    let v, body = match Syntax.as_forall term with Some shape -> shape | None ->
      Refusal.refuse "induct: the goal has fewer parameters than the principle's predicate takes" in
    let vs, body = binders (count - 1) body in v :: vs, body in
  let variables, body = binders count goal.w in
  let instance = try Proof_facts.specialise ~syntax ~fixed:goal.ctx [Syntax.make_abstractions (variables, body)] principle |> Conversion.beta_rule
    with Refusal.Refused _ -> Refusal.refuse "induct: the principle's predicate cannot be instantiated at this goal" in
  Tactics.admit "induct" goal instance;
  let premise, conclusion = match Syntax.as_implication (Kernel.conclusion instance)
    with Some shape -> shape | None -> Refusal.refuse "induct: the principle does not conclude the goal" in
  if not (Kernel.alpha_equal conclusion goal.w) then Refusal.refuse "induct: the principle does not conclude the goal";
  ([{goal with w = premise}], fun proofs -> Logic.modus_ponens instance (Tactics.one_just proofs))

let relation_induction ~syntax ?(chained = []) application (goal : Tactics.goal) =
  let open Kernel in
  let open Syntax in
  let major = conclusion application.major in
  (* The other chained facts are premises of the property, as in Isabelle,
     and so fix nothing; a conjunction bundle holding the major premise, such
     as assms, is read as context instead. *)
  let carried = List.fold_left (fun carried theorem ->
      if List.exists (alpha_equal major) (strip_conjunctions (conclusion theorem))
         || List.exists (fun kept -> alpha_equal (conclusion kept) (conclusion theorem)) carried
      then carried else carried @ [theorem]) [] chained in
  let carried_statement statement = List.exists (fun theorem -> alpha_equal (conclusion theorem) statement) carried in
  let other_facts = List.filter (fun (_,theorem) ->
      not (alpha_equal (conclusion theorem) major) && not (carried_statement (conclusion theorem)))
      (goal.asl @ goal.ambient) in
  let other_statements = List.concat_map (fun (_,theorem) ->
      List.concat_map strip_conjunctions (conclusion theorem :: hypotheses theorem)) other_facts
      |> List.filter (fun statement -> not (alpha_equal statement major) && not (carried_statement statement)) in
  let fixed = free_variables_of_list other_statements in
  (* Abstract varying arguments; retain shared context parameters by equalities
     in the motive. Conjunction bundles such as assms must not accidentally fix
     the major premise's varying arguments. *)
  let _,binders = List.fold_left (fun (avoid,binders) argument ->
      let name = if is_variable argument then fst (destruct_variable argument) else "argument" in
      let variable = Tactics.readable_variant avoid (make_variable (name,type_of argument)) in
      variable :: avoid,binders @ [variable])
      (goal.ctx @ free_variables goal.w,[]) application.predicate_arguments in
  let replacements,guarded = List.fold_left2 (fun (replacements,guarded) argument variable ->
      if is_variable argument && not (term_member argument fixed)
         && not (Syntax.replaces replacements argument) then
        replacements @ [variable,Kernel.to_variable argument],guarded
      else replacements,guarded @ [variable,argument]) ([],[]) application.predicate_arguments binders in
  let guards = List.map (fun (variable,argument) -> make_equation (variable,substitute replacements argument)) guarded in
  let varies statement = replacements <> [] &&
    let free = free_variables statement in
    List.exists (fun (_,variable) -> term_member (Kernel.var_term variable) free) replacements in
  let premises = List.filter (fun theorem -> varies (conclusion theorem)) carried in
  let property = List.fold_right (fun theorem property ->
      make_implication (substitute replacements (conclusion theorem),property)) premises (substitute replacements goal.w) in
  let predicate = make_abstractions (binders,
      List.fold_right (fun guard property -> make_implication (guard,property)) guards property) in
  let instance = Proof_facts.specialise ~syntax ~fixed:goal.ctx [predicate] application.theorem |> Conversion.beta_rule in
  Tactics.admit "induct" goal instance;
  Tactics.admit "induct" goal application.major;
  let premise,_ = destruct_implication (conclusion instance) in
  let dependent theorem = replacements <> [] &&
    let free = free_variables_of_list (conclusion theorem :: hypotheses theorem) in
    List.exists (fun (_,variable) -> term_member (Kernel.var_term variable) free) replacements in
  let asl = List.filter (fun (_,theorem) ->
      not (alpha_equal (conclusion theorem) (conclusion application.major)) && not (dependent theorem)) goal.asl in
  let ambient = List.filter (fun (_,theorem) -> not (dependent theorem)) goal.ambient in
  [{goal with w=premise;asl;ambient}], fun proofs ->
    let conclusion = Logic.specialise_list application.arguments (Logic.modus_ponens instance (Tactics.one_just proofs)) |> Conversion.beta_rule in
    let theorem = Logic.modus_ponens conclusion application.major |> Conversion.beta_rule in
    let theorem = List.fold_left (fun theorem (_,argument) ->
        let argument = right_side (Kernel.conclusion (Conversion.beta_normalise_conversion argument)) in
        Logic.modus_ponens theorem (Conversion.reflexive argument)) theorem guarded in
    let theorem = List.fold_left (fun theorem premise ->
        Logic.modus_ponens theorem (Conversion.beta_rule premise)) theorem premises in
    Kernel.equality_modus_ponens (Conversion.sym (Conversion.beta_normalise_conversion goal.w)) theorem

(* The types of a rule's first [count] predicates that the goal settles,
   by matching the rule's conclusion against it, so that predicates written
   without types are elaborated at the goal's types rather than at fresh,
   already rigid ones; [None] for one whose type the goal leaves open. *)
let predicate_types ~syntax principle (goal : Tactics.goal) count =
  try
    let principle = Rewrite.types_apart_from (goal.w :: goal.ctx) principle in
    let parameters, _ = Syntax.strip_forall (Kernel.conclusion principle) in
    let avoid = goal.ctx @ Kernel.free_variables goal.w in
    let variables, body = Logic.specialise_all_variables avoid principle in
    let predicates = List.filteri (fun index _ -> index < count)
        (List.filter_map (fun (parameter, variable) ->
             if Option.is_some (Dictionary.class_of syntax (Kernel.type_of parameter)) then None else Some variable)
            (List.combine (List.filteri (fun index _ -> index < List.length variables) parameters) variables)) in
    let _, conclusion = Syntax.destruct_implication (Kernel.conclusion body) in
    let protected = goal.ctx @ Kernel.context principle @ Kernel.free_variables_of_list (Kernel.hypotheses principle) in
    let _, types = Dictionary_matching.higher_match ~fixed:(Rewrite.hypothesis_types principle) protected conclusion goal.w in
    let rigid = List.concat_map Kernel.term_type_variables
        (goal.w :: goal.ctx @ Kernel.context principle @ Kernel.hypotheses principle) in
    List.map (fun predicate ->
        let expected = Kernel.substitute_types types (Kernel.type_of predicate) in
        if List.for_all (fun ty -> Syntax.type_member ty rigid) (Kernel.type_variables expected) then Some expected else None)
      predicates
  with Refusal.Refused _ -> []

let tactic ?(facts = []) ~syntax ~term request principle = match request with
  | Parameter request -> Tactics.induct_on ~arbitrary:request.arbitrary request.parameters (induction ~syntax principle)
  | Rule request -> fun goal ->
      match if request.predicates <> [] then None else supplied_relation principle goal facts with
      | Some application -> relation_induction ~syntax ~chained:facts application goal
      | None ->
      let predicates = match request.predicates with
        | [] ->
            let variables, body = Syntax.strip_forall goal.Tactics.w in
            let _, conclusion = match Syntax.as_implication body with Some shape -> shape | None ->
              Refusal.refuse "induct: rule induction needs a relation premise or a chained relation fact" in
            [Syntax.make_abstractions (variables, conclusion)]
        | ranges ->
            let expected = predicate_types ~syntax principle goal (List.length ranges) in
            List.mapi (fun index range -> term ?expected:(Option.join (List.nth_opt expected index)) goal range) ranges in
      (* A relation with a class context quantifies its dictionaries first;
         as in parameter induction, the predicates pass over them and the
         dictionaries are the goal's. *)
      let instance = Proof_facts.specialise ~syntax ~fixed:goal.ctx predicates principle |> Conversion.beta_rule in
      Tactics.admit "induct" goal instance;
      let premise, conclusion = Syntax.destruct_implication (Kernel.conclusion instance) in
      if not (Kernel.alpha_equal conclusion goal.w) then
        Refusal.refuse "induct: the instantiated rule does not conclude this goal; supply its parameters and predicates explicitly";
      [ {goal with w = premise} ], fun proofs -> Logic.modus_ponens instance (Tactics.one_just proofs)

let coinduction_type ~syntax principle (goal : Tactics.goal) =
  (* The conclusion settles the invariant's argument types before its source
     is elaborated. Otherwise an unconstrained lambda receives fresh type
     variables which are already rigid by the time the tactic meets the goal.
     The principle's generic types are distinct from equally named fixed
     types in the goal and must be renamed apart before matching. *)
  try
    let principle = Rewrite.types_apart_from (goal.w :: goal.ctx) principle in
    let parameters, _ = Syntax.strip_forall (Kernel.conclusion principle) in
    match List.find_opt (fun variable ->
        Option.is_none (Dictionary.class_of syntax (Kernel.type_of variable))) parameters with
    | None -> None
    | Some predicate ->
    let avoid = goal.ctx @ Kernel.free_variables goal.w in
    let _, body = Logic.specialise_all_variables avoid principle in
    let _, conclusion = Syntax.destruct_implication (Kernel.conclusion body) in
    let _, conclusion = Syntax.strip_forall conclusion in
    let _, pattern = Syntax.destruct_implication conclusion in
    let protected = goal.ctx @ Kernel.context principle @ Kernel.free_variables_of_list (Kernel.hypotheses principle) in
    let _, types = Dictionary_matching.higher_match
        ~fixed:(Rewrite.hypothesis_types principle) protected pattern goal.w in
    let expected = Kernel.substitute_types types (Kernel.type_of predicate) in
    let rigid = List.concat_map Kernel.term_type_variables
        (goal.w :: goal.ctx @ Kernel.context principle @ Kernel.hypotheses principle
         @ Kernel.free_variables (Kernel.conclusion principle)) in
    if List.for_all (fun ty -> Syntax.type_member ty rigid) (Kernel.type_variables expected)
    then Some expected else None
  with Refusal.Refused _ -> None

let coinduct ~syntax invariant principle goal =
  let instance = Proof_facts.specialise ~syntax ~fixed:goal.Tactics.ctx [invariant] principle |> Conversion.beta_rule in
  Tactics.admit "coinduct" goal instance;
  let preservation, _ = Syntax.destruct_implication (Kernel.conclusion instance) in
  Tactics.subgoal_then preservation (fun proof goal ->
      let _, conclusion = Logic.specialise_all_variables (goal.Tactics.ctx @ Kernel.free_variables goal.w @ Kernel.free_variables_of_list (List.map (fun (_, th) -> Kernel.conclusion th) goal.asl)) (Logic.modus_ponens instance proof) in
      let _, pattern = Syntax.destruct_implication (Kernel.conclusion conclusion) in
      let protected = goal.Tactics.ctx @ Kernel.context principle @ Kernel.free_variables_of_list (Kernel.hypotheses principle) @ Kernel.free_variables invariant in
      let _, types as substitution = Dictionary_matching.higher_match ~fixed:(Rewrite.hypothesis_types principle) protected pattern goal.w in
      if not (Kernel.term_equal (Kernel.instantiate types invariant) invariant) then Refusal.refuse "coinduct: the invariant's rigid types cannot change";
      let conclusion = Conversion.instantiate_substitution substitution conclusion |> Conversion.beta_rule in
      Tactics.admit "coinduct" goal conclusion;
      let initial, result = Syntax.destruct_implication (Kernel.conclusion conclusion) in
      if not (Kernel.alpha_equal result goal.w) then Refusal.refuse "coinduct: the principle does not conclude this goal";
      [ {goal with w = initial} ], function
      | [proof] -> Logic.modus_ponens conclusion proof
      | _ -> Refusal.refuse "coinduct: expected an initial-invariant proof") goal
