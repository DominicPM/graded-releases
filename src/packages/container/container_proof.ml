[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

let discharge_premise law fact =
  let premise,_ = destruct_implication (conclusion law) in
  modus_ponens law (Conversion_proof.by_normal premise fact)

(* Split a fact into the rules a search uses best: the conjuncts of its body
   and both directions of a propositional equation, under its quantifiers. *)
let rec rules fact =
  let variables,instance = specialise_all_variables [] fact in
  let close = generalise_list variables and body = conclusion instance in
  if is_conjunction body then
    let left,right = conjunct_pair instance in rules (close left) @ rules (close right)
  else if is_equation body && type_equal (type_of (left_side body)) prop_type then
    let forward,backward = equality_implication_rule instance in [close forward;close backward]
  else [fact]

(* [term], beta-normal, with each beta-normal application of [operation],
   an abstraction, to as many arguments as it has binders replaced by the
   application of [variable] to them. *)
let fold_operation (operation,variable) term =
  let binders,body = strip_abstractions operation in
  let pattern = Matching.beta_norm body in
  let fixed = List.filter (fun free -> not (List.exists (term_equal free) binders)) (free_variables pattern) in

  let instance term =
    match Matching.first_order ~fixed:(type_variables (type_of operation)) fixed pattern term with
    | substitution,_ -> List.fold_right (fun binder arguments -> Option.bind arguments (fun arguments ->
          Option.map (fun (argument,_) -> argument :: arguments)
            (List.find_opt (fun ((_ : term),(bound : var)) -> term_equal binder (var_term bound)) substitution)))
        binders (Some [])
    | exception (Matching.Match_miss _ | Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None in
  let rec fold term =
    match instance term with
    | Some arguments -> make_applications (variable,List.map fold arguments)
    | None when is_application term -> let operator,operand = destruct_application term in
        make_application (fold operator,fold operand)
    | None when is_abstraction term -> let binder,body = destruct_abstraction term in
        make_abstraction (binder,fold body)
    | None -> term in
  fold term

let derive ?(depth=8) ?(opaque=[]) facts goal =
  let facts = List.concat_map (fun fact -> rules (conversion_rule beta_normalise_conversion fact)) facts in
  let normalized = beta_normalise_conversion goal in
  let statement = List.fold_right (fun fact goal -> make_implication (conclusion fact,goal))
      facts (right_side (conclusion normalized)) in
  (* Operations whose applications unfold to compound formulas are searched
     as opaque relations, then read back at their definitions. *)
  let opaque = List.filter_map (fun operation ->
    if not (is_abstraction operation) then None else
    let variable = variant (free_variables statement) (make_variable ("operation",type_of operation)) in
    Some (operation,variable)) opaque in
  let folded = List.fold_left (fun term operation -> fold_operation operation term) statement opaque in
  let proof = Tactics.prove ~bound:World.intuitionistic folded (Iprover.iprover ~depth []) in
  let proof = if opaque = [] then proof else
    Conversion_proof.by_normal statement (instantiate_theorem (List.map (fun (operation,variable) -> operation,to_variable variable) opaque) proof) in
  equality_modus_ponens (sym normalized) (List.fold_left modus_ponens proof facts)

let derive_law ?opaque facts goal =
  let variables,body = strip_forall goal in
  if is_equation body && type_equal (type_of (left_side body)) prop_type then
    let left,right = destruct_equation body in
    generalise_list variables
      (implication_antisymmetry_rule (derive ?opaque facts (make_implication (left,right)))
         (derive ?opaque facts (make_implication (right,left))))
  else derive ?opaque facts goal

(* [⊢ ∀xs ys. a1 ⇒ … ⇒ an ⇒ Q] from [fact], [⊢ ∀xs. P1 ⇒ … ⇒ Pk ⇒ Q],
   for [a1 … an] the conjuncts of the antecedents [P1 … Pk] under their
   existentials [ys], once beta-normal: the fact as a search meets its
   antecedents once an assumption's existentials, such as those a
   composite container's contents put over intermediate values, are taken
   apart. *)
let curried fact =
  let fact = conversion_rule beta_normalise_conversion fact in
  let variables,body = strip_forall (conclusion fact) in
  let rec antecedents term =
    if is_implication term then
      let antecedent,consequent = destruct_implication term in
      let rest,final = antecedents consequent in
      antecedent :: rest,final
    else [],term in
  let premises,consequent = antecedents body in
  let rec split avoid term =
    if is_exists term then
      let x,body = destruct_exists term in
      let fresh = variant avoid x in
      let body = if term_equal fresh x then body else substitute [fresh,to_variable x] body in
      let bound,atoms = split (fresh :: avoid) body in
      fresh :: bound,atoms
    else if is_conjunction term then
      let left,right = destruct_conjunction term in
      let left_bound,left_atoms = split avoid left in
      let right_bound,right_atoms = split (left_bound @ avoid) right in
      left_bound @ right_bound,left_atoms @ right_atoms
    else [],[term] in
  let bound,atoms,_ = List.fold_left (fun (bound,atoms,avoid) premise ->
    let more,parts = split avoid premise in
    bound @ more,atoms @ parts,more @ avoid) ([],[],variables @ free_variables (conclusion fact)) premises in
  derive [fact] (make_iterated_forall (variables @ bound,
    List.fold_right (fun atom goal -> make_implication (atom,goal)) atoms consequent))

let unfolding rules =
  (* A rule whose sides agree once beta-normal is not needed, and could be
     applied without end. *)
  let rules = List.filter (fun rule ->
      let _,equation = strip_forall (conclusion (conversion_rule beta_normalise_conversion rule)) in
      not (alpha_equal (left_side equation) (right_side equation))) rules in
  let attempt conversion term = try conversion term with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> reflexive term in
  then_conversion (attempt (Rewrite.pure_rewrite_conversion rules))
    (then_conversion (attempt beta_normalise_conversion) (attempt Matching.eta_conversion))

let by_unfolding rules expected theorem =
  if alpha_equal expected (conclusion theorem) then theorem
  else
    let normalize = unfolding rules in
    let stated = normalize expected and proved = normalize (conclusion theorem) in
    if not (alpha_equal (right_side (conclusion stated)) (right_side (conclusion proved))) then
      Refusal.refuse "by_unfolding: the statement and the theorem unfold differently";
    equality_modus_ponens (sym stated) (equality_modus_ponens proved theorem)
