(** Branch metadata and splitting for induction and case rules. Names are
    read off checked theorems; every branch stays an obligation whose proof
    reconstructs the result through derived rules. *)

let conjuncts term =
  let rec collect result = function
    | [] -> List.rev result
    | term :: rest ->
        Work_budget.step ();
        match (Syntax.as_conjunction term) with
        | Some (left, right) -> collect result (left :: right :: rest)
        | None -> collect (term :: result) rest in
  collect [] [term]

let predicate_body_term ?control count term =
  if count < 1 then invalid_arg "induction requires at least one predicate";
  let rec take count predicates term =
    if count = 0 then List.rev predicates, term else begin
      Work_budget.step ();
      Option.iter Search_control.poll control;
      let predicate, body = Syntax.destruct_forall term in
      take (count - 1) (predicate :: predicates) body
    end in
  take count [] term

(* Names read off constructors can coincide, as [Suc] does for the
   branches [P (Suc 0)] and [P (Suc (Suc n))]: each that does is numbered
   by its position instead, and should a number meet another branch's
   name, every branch is numbered. *)
let distinct_names names =
  let numbered index = "case" ^ string_of_int (index + 1) in
  let counts = Hashtbl.create 8 in
  List.iter (fun name -> Hashtbl.replace counts name (1 + Option.value ~default:0 (Hashtbl.find_opt counts name))) names;
  let renamed = List.mapi (fun index name -> if Hashtbl.find counts name > 1 then numbered index else name) names in
  if List.compare_length_with (List.sort_uniq String.compare renamed) (List.length renamed) = 0 then renamed
  else List.mapi (fun index _ -> numbered index) names

let induction_cases_term ~predicates:count term =
  let predicates, body = predicate_body_term count term in
  let premises, _ = Syntax.destruct_implication body in
  let rec classify term =
    match (Syntax.as_conjunction term) with
    | Some (left, right) -> Proof_case.Both (classify left, classify right)
    | None -> if List.exists (fun predicate -> Kernel.is_free_in predicate term) predicates then Proof_case.Induction else Proof_case.Ordinary in
  let cases = List.mapi (fun index premise ->
      let _, body = Syntax.strip_forall premise in
      let rec consequent premises term =
        match (Syntax.as_implication term) with
        | Some (p, q) -> consequent (classify p :: premises) q
        | None -> List.rev premises, term in
      let premises, result = consequent [] body in
      let head, args = Syntax.strip_applications result in
      if not (List.for_all (fun term -> Syntax.term_member (fst (Syntax.strip_applications term)) predicates) (conjuncts result)) then
        Refusal.refuse "induction branch does not conclude its predicates";
      let name = match count, Syntax.term_member head predicates, args with
        | 1, true, [argument] -> (try
            let constructor, _ = Syntax.strip_applications argument in
            Ident.basename (Ident.of_string (fst (Syntax.destruct_constant constructor)))
          with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> "case" ^ string_of_int (index + 1))
        | _ -> "case" ^ string_of_int (index + 1) in
      Proof_case.{name; premises}) (conjuncts premises) in
  List.map2 (fun (case : Proof_case.t) name -> {case with name})
    cases (distinct_names (List.map (fun (case : Proof_case.t) -> case.name) cases))

let induction_cases ~predicates theorem = induction_cases_term ~predicates (Kernel.conclusion theorem)

let split_induction ~control ~predicates theorem =
  let _, body = predicate_body_term ~control predicates (Kernel.conclusion theorem) in
  let shape, _ = Syntax.destruct_implication body in
  let rec tactic shape goal =
    Search_control.step control;
    match (Syntax.as_conjunction shape) with
    | Some (left, right) -> Tactics.thenl Tactics.conj_tac [tactic left; tactic right] goal
    | None -> Tactics.all_tac goal in
  tactic shape

let cases ~control theorem =
  let inspect () = Work_budget.step (); Search_control.poll control in
  let rec alternatives acc term =
    inspect ();
    match (Syntax.as_disjunction term) with
    | Some (left, right) -> alternatives (left :: acc) right
    | None -> List.rev (term :: acc) in
  let alternatives = alternatives [] (Kernel.conclusion theorem) in
  let rec parameters acc term =
    inspect ();
    match (Syntax.as_exists term) with
    | Some (v, body) -> parameters (v :: acc) body
    | None -> List.rev acc, term in
  let branches = List.map (parameters []) alternatives in
  let names = List.mapi (fun index (_, body) ->
      inspect ();
      try
        let _, value = Syntax.destruct_equation body in
        let head, _ = Syntax.strip_applications value in
        Ident.basename (Ident.of_string (fst (Syntax.destruct_constant head)))
      with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> "case" ^ string_of_int (index + 1)) branches |> distinct_names in
  let tactic (goal : Tactics.goal) =
    Search_control.step control;
    Tactics.admit "cases" goal theorem;
    let goals = List.map (fun (variables, body) ->
        inspect ();
        (* Existential witnesses belong to the case theorem, not to the
           surrounding goal. Freshen them before binding the branch: a
           constructor field named m must not capture the goal's m. *)
        let avoid = goal.ctx @ Kernel.free_variables goal.w @ List.filter (fun v -> not (Syntax.term_member v variables)) (Kernel.free_variables body)
          @ Tactics.assumption_frees goal.asl in
        let _, substitutions = List.fold_left (fun (avoid, substitutions) variable ->
            let fresh = Tactics.readable_variant avoid variable in
            fresh :: avoid, (fresh, Kernel.to_variable variable) :: substitutions) (avoid, []) variables in
        let substitutions = List.rev substitutions in
        let variables = List.map fst substitutions in
        let body = Kernel.substitute substitutions body in
        {goal with w = Syntax.make_iterated_forall (variables, Syntax.make_implication (body, goal.w))}) branches in
    goals, (fun proofs ->
      if List.length proofs <> List.length branches then
        Internal_error.violated "a case analysis's justification received other than one proof for each branch";
      let branches = Array.of_list branches and proofs = Array.of_list proofs in
      Logic.disj_elim alternatives theorem (fun index premise ->
          Search_control.step control;
          let variables, _ = branches.(index) in
          let branch = proofs.(index) in
          Logic.choose_chain_fresh goal.ctx (List.length variables) premise (fun witnesses hypothesis ->
              Logic.modus_ponens (Logic.specialise_list witnesses branch) hypothesis)) 0) in
  names, tactic

let continuation ~control theorem =
  let inspect () = Work_budget.step (); Search_control.poll control in
  inspect ();
  let result, body = match Syntax.as_forall (Kernel.conclusion theorem)
    with Some shape -> shape | None -> Refusal.refuse "a case rule must quantify its result proposition" in
  if not (Kernel.type_equal (Kernel.type_of result) Kernel.prop_type) then Refusal.refuse "a case rule must quantify its result proposition";
  let rec clauses acc body =
    inspect ();
    match (Syntax.as_implication body) with
    | Some (premise, rest) -> clauses (premise :: acc) rest
    | None when Kernel.term_equal body result -> List.rev acc
    | None -> Refusal.refuse "a case rule must conclude its quantified result" in
  let branches = clauses [] body in
  if branches = [] then Refusal.refuse "a case rule requires at least one alternative";
  let rec strip_foralls term =
    inspect ();
    match (Syntax.as_forall term) with
    | Some (_, body) -> strip_foralls body
    | None -> term in
  List.iter (fun branch ->
      let body = strip_foralls branch in
      let assumptions = clauses [] body in
      if List.exists (fun assumption -> inspect (); Kernel.is_free_in result assumption) assumptions then
        Refusal.refuse "the case result must not occur in its assumptions") branches;
  let tactic (goal : Tactics.goal) =
    Search_control.step control;
    Tactics.admit "cases" goal theorem;
    let instance = Logic.specialise goal.w theorem in
    let goals = List.map (fun branch ->
        inspect ();
        {goal with w = Kernel.substitute [goal.w, Kernel.to_variable result] branch}) branches in
    goals, (fun proofs ->
        if List.length proofs <> List.length goals then
          Internal_error.violated "a case analysis's justification received other than one proof for each alternative";
        List.fold_left (fun rule proof -> Search_control.step control; Logic.modus_ponens rule proof) instance proofs) in
  List.length branches, tactic

let labels name = [name; name ^ ".hyps"; name ^ ".IH"; name ^ ".prems"]

let missing_prems_note ~bound name =
  let text = Ident.to_string name in
  let suffix = ".prems" in
  let length = String.length text and tail = String.length suffix in
  if length > tail && String.sub text (length - tail) tail = suffix && bound (String.sub text 0 (length - tail)) then
    let case = String.sub text 0 (length - tail) in
    Some ("unknown fact " ^ text ^ ": case " ^ case ^ " introduced no premise beyond the induction rule's own. Either no fact was chained \
             into the induction, or the induction generalised variables, under which the premises stay \
             in the case's goal: those given as arbitrary:, and any ∀ left at the head of the statement's \
             shows. Name the generalised variables after the rule's parameters, as in case (" ^ case
          ^ " fields v), to fix them and introduce the premises as " ^ text
          ^ "; otherwise introduce them with fix and assume")
  else None

let enter ~control ~case ~parameters =
  let module Names = Set.Make (struct
    type t = string
    let compare a b = Work_budget.step (); String.compare a b
  end) in
  let inspect () = Work_budget.step (); Search_control.poll control in
  let name = case.Proof_case.name in
  let rec parameters_ names goal =
    Search_control.step control;
    match (Syntax.as_forall goal.Tactics.w) with
    | Some (variable, _) ->
        let variable, names = match names with
          | next :: rest -> Kernel.make_variable (next, Kernel.type_of variable), rest
          | [] -> Tactics.readable_variant goal.ctx variable, [] in
        Tactics.then_ (Tactics.x_gen_tac variable) (parameters_ names) goal
    | None -> premises ~opened:false names case.premises [] goal
  and premises ~opened names descriptions bindings goal =
    Search_control.step control;
    match (Syntax.as_implication goal.Tactics.w) with
    | Some _ ->
        (* A premise past the rule's own is one the instantiated predicate
           exposes, such as a fact chained into the induction: [name.prems]. *)
        let description, remaining, exposed = match descriptions with
          | first :: rest -> first, rest, false | [] -> Proof_case.Ordinary, [], true in
        let rec described description theorem = match description with
          | Proof_case.Both (left, right) ->
              described left (Logic.left_conjunct theorem) @ described right (Logic.right_conjunct theorem)
          | Ordinary -> List.map (fun th -> false, th) (Logic.conjuncts theorem)
          | Induction -> List.map (fun th -> true, th) (Logic.conjuncts theorem) in
        let label theorem =
          let added = List.concat_map (fun (induction, th) ->
              [Tactics.label_tac "this" th; Tactics.label_tac name th; Tactics.label_tac (name ^ ".hyps") th]
              @ (if induction then [Tactics.label_tac (name ^ ".IH") th] else [])
              @ (if exposed then [Tactics.label_tac (name ^ ".prems") th] else [])) (described description theorem) in
          (* Keep the premise itself as a logical assumption. Its named
             conjuncts are derived proofs whose hypotheses still contain it. *)
          (* Delay labels until all premises have been introduced. Label tactics
             prepend facts, so reverse the complete source-order bundle once,
             including both successive premises and their conjuncts. *)
          Tactics.then_ (Tactics.assume_tac theorem)
            (premises ~opened names remaining (List.rev_append added bindings)) in
        Tactics.disch_then label goal
    | None ->
        (* Once the rule's own premises are in, a universal quantifier
           left in the goal binds a variable the induction generalised
           ([arbitrary:]). Naming a variable beyond the rule's parameters
           fixes it, and the rest fresh; the premises beneath then enter as
           [name.prems]. Without names the goal keeps its quantifiers. *)
        match descriptions, names, (Syntax.as_forall goal.Tactics.w) with
        | [], _, Some (variable, _) when opened || names <> [] ->
            let variable, rest = match names with
              | next :: rest -> Kernel.make_variable (next, Kernel.type_of variable), rest
              | [] -> Tactics.readable_variant goal.ctx variable, [] in
            Tactics.then_ (Tactics.x_gen_tac variable) (premises ~opened:true rest [] bindings) goal
        | _ ->
            if names <> [] then Refusal.refuse ("case " ^ name ^ " has fewer parameters than the names supplied");
            Tactics.every bindings goal in
  fun goal ->
    (* Names are checked where the case is entered, not at the next claim
       that happens to parse one of them. *)
    let rec validate seen = function
      | [] -> ()
      | parameter :: rest ->
          inspect ();
          if Names.mem parameter seen then
            Refusal.refuse ("case " ^ name ^ " names the parameter " ^ parameter ^ " twice");
          if List.exists (fun v -> inspect (); fst (Syntax.destruct_variable v) = parameter) goal.Tactics.ctx then
            Refusal.refuse ("case parameter " ^ parameter ^ " is already a fixed variable; choose a fresh name");
          validate (Names.add parameter seen) rest in
    validate Names.empty parameters;
    (* As in Isabelle, the case's premises become the current facts, so
       that [then] chains them; the facts current before it are not. *)
    let goal = {goal with Tactics.asl = List.map (fun (label, th) ->
        inspect ();
        (if label = "this" then "" else label), th) goal.Tactics.asl} in
    parameters_ parameters goal
