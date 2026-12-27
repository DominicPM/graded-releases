[@@@warning "+4"]

open Kernel
open Syntax
open Conversion

let bound_of goal theorems =
  List.fold_left (fun bound theorem -> World.join bound (grade theorem)) (term_support goal) theorems

(* Prove [goal] by [tactic] at the grades of [goal] and [theorems], naming
   the operation whose compatibility a failure leaves unshown. A container
   layer and its laws are a function of the datatype alone, kept for every
   proof that later stores it, some only when first wanted, so the proof
   charges no work budget of the proof that happens to want it first
   ({!Work_budget.uncharged}): it succeeds or fails alike wherever and
   whenever it is wanted, bounded only by its tactic's own search. The
   scopes around it still observe its work, so cancelling the request that
   wants it stops it. Those of a list take about twenty thousand units of
   work, and the relator of the SQL expression syntax more than ten million. *)
let prove ~operation goal theorems tactic =
  try Work_budget.uncharged (fun () -> Tactics.prove ~bound:(bound_of goal theorems) goal tactic)
  with Refusal.Refused {origin; reason = message} ->
    Refusal.refuse_as origin (Printf.sprintf "container compatibility: %s: %s" operation message)

(* Rewrite with the induction hypotheses and [rules], then once more after
   beta reduction, which applying a field's operation in public form
   leaves to do. *)
let compute rules = Tactics.(
  assum_list (fun assumptions -> rewrite_tac (assumptions @ rules)) >>
  conv_tac beta_normalise_conversion >>
  assum_list (fun assumptions -> rewrite_tac (assumptions @ rules)))

let normal = conversion_rule beta_normalise_conversion

let beta_normal term = right_side (conclusion (beta_normalise_conversion term))

(* The value a container stores [t] as, when its contents at a position is
   an equation [t = value], as a function space's [t = g (fst i)]. *)
let stored_value t stored =
  if not (is_equation stored) then None else
  let left,right = destruct_equation stored in
  if alpha_equal left t && not (is_free_in t right) then Some right
  else if alpha_equal right t && not (is_free_in t left) then Some left
  else None

(* A nested argument's facts relating the values [t] it stores at a
   position [i] to the datatype's membership, [∀t. member ⇒ holds ⇒ ∃i.
   stored ∧ reads] and [∀i t. stored ⇒ reads ⇒ member ∧ holds], with the
   stored value substituted for [t] where the container's contents is the
   equation [t = value]: a search does not substitute equals. *)
let substituted ~i ~t ~value ~stored ~member ~holds ~reads forward backward =
  let stored = beta_normal stored and member = beta_normal member and holds = beta_normal holds
  and reads = beta_normal reads in
  let at_value term = beta_normal (substitute [value,to_variable t] term) in
  let forward = Conversion_proof.by_normal (make_forall (t,make_implication (member,make_implication (holds,
      make_exists (i,make_conjunction (stored,reads)))))) forward in
  let found = Logic.undischarge (Logic.undischarge (Logic.specialise t forward)) in
  let stored_fact,read = Logic.conjunct_pair (assumption (make_conjunction (stored,reads))) in
  let equation = if alpha_equal (left_side stored) t then stored_fact else sym stored_fact in
  let moved = substitution_rule [equation] read in
  let witnessed = Logic.exists (make_exists (i,conclusion moved)) i moved in
  let forward = Logic.generalise t (Logic.discharge member (Logic.discharge holds (Logic.choose i found witnessed))) in
  let backward = Conversion_proof.by_normal (make_iterated_forall ([i;t],make_implication (stored,make_implication (reads,
      make_conjunction (member,holds))))) backward in
  let at = Conversion_proof.by_normal (make_implication (at_value stored,make_implication (at_value reads,
      make_conjunction (at_value member,at_value holds)))) (Logic.specialise_list [i;value] backward) in
  [forward;Logic.generalise i (Logic.modus_ponens at (reflexive value))]

let nestings (datatype : Datatype.t) =
  List.concat_map (fun (constructor : Datatype.constructor) ->
    List.filter_map (function Datatype.Nested nesting -> Some nesting | Field _ | Rec -> None) constructor.arguments)
    datatype.constructors

(* The induction hypotheses [every P u] of the nested arguments in [goal],
   for [P] the induction's [predicate], each read through its container's
   public universal predicate as [∀x. member x u ⇒ P x], beta-normal. A
   container whose universal predicate reduces to its structure, as a
   product's [P (fst u) ∧ P (snd u)], has its hypothesis assumed in parts,
   from which it is assembled. *)
let nested_hypotheses (datatype : Datatype.t) predicate (goal : Tactics.goal) =
  let assumed = List.map snd goal.asl in
  let rec assemble statement = match List.find_opt (fun fact -> alpha_equal (conclusion fact) statement) assumed with
    | Some fact -> Some fact
    | None when is_conjunction statement ->
        let left,right = destruct_conjunction statement in
        (match assemble left,assemble right with
         | Some left,Some right -> Some (Logic.conj left right)
         | _ -> None)
    | None -> None in
  let candidates = List.fold_left (fun found u -> if List.exists (alpha_equal u) found then found else found @ [u]) []
      (List.concat_map (fun fact -> free_variables (conclusion fact)) assumed) in
  List.concat_map (fun (nesting : Datatype_registry.nesting) ->
    let ty = Datatype.argument_type datatype.ty (Datatype.Nested nesting) in
    List.filter_map (fun u -> match normal (Logic.specialise_matching_list [predicate;u] nesting.every_member) with
      | law -> Option.map (fun fact -> nesting,u,equality_modus_ponens law fact) (assemble (left_side (conclusion law)))
      | exception Refusal.Refused _ -> None)
      (List.filter (fun u -> type_equal (type_of u) ty) candidates)) (nestings datatype)

let mapping (datatype : Datatype.t) ~(derived : Container_map.t) ~rules ~constant ~equations =
  if not (type_equal (type_of constant) (type_of derived.constant)) then
    invalid_arg "container compatibility: an existing map must have the derived map's type";
  let functions,_ = destruct_function_type (type_of derived.constant) in
  let value = make_variable ("value",datatype.ty) and f = make_variable ("f",functions) in
  let goal = make_iterated_forall ([value;f],make_equation (
    make_applications (derived.constant,[f;value]),make_applications (constant,[f;value]))) in
  let rules = rules @ equations in
  let predicate = let value,body = destruct_forall goal in make_abstraction (value,body) in
  (* Both maps map a nested argument by its container's map, which agree
     as the two maps agree on its members. *)
  let congruences goal = Tactics.every (List.map (fun ((nesting : Datatype_registry.nesting),u,members) ->
    let congruence = Logic.specialise_matching_list
        [make_application (derived.constant,f);make_application (constant,f);u] nesting.congruence in
    let premise,_ = destruct_implication (conclusion congruence) in
    let agree = Container_proof.derive [members] premise in
    Tactics.assume_tac (Logic.generalise f (Container_proof.discharge_premise congruence agree)))
    (nested_hypotheses datatype predicate goal)) goal in
  let laws = List.map (fun (nesting : Datatype_registry.nesting) -> nesting.congruence) (nestings datatype) in
  let proof = prove ~operation:"map" goal (datatype.induct :: rules @ laws) Tactics.(
    Datatype.induction_tactic datatype >> repeat conj_tac >>
    repeat (gen_tac <|> disch_then strip_assume_tac) >> congruences >> compute rules) in
  Logic.generalise_list [f;value] (Logic.specialise_list [value;f] proof)

(* [⊢ ∀a b. a = b ⇒ b = a] at the type of each field: what remains of a
   relator's agreement compares the same fields, perhaps in another order
   and orientation. *)
let symmetry (datatype : Datatype.t) =
  let types = List.concat_map (fun (constructor : Datatype.constructor) ->
      List.filter_map (function Datatype.Field ty -> Some ty | Rec | Nested _ -> None) constructor.arguments)
      datatype.constructors in
  List.map (fun ty ->
    let a = make_variable ("a",ty) and b = make_variable ("b",ty) in
    let equal = make_equation (a,b) in
    Logic.generalise_list [a;b] (Logic.discharge equal (sym (assumption equal))))
    (List.sort_uniq type_compare types)

let relator (datatype : Datatype.t) ~derived ~rules ~constant ~equations =
  if not (type_equal (type_of constant) (type_of derived)) then
    invalid_arg "container compatibility: an existing relation lift must have the derived lift's type";
  let relation_type,rest = destruct_function_type (type_of derived) in
  let _,rest = destruct_function_type rest in
  let other_type,_ = destruct_function_type rest in
  let left = make_variable ("left",datatype.ty) and right = make_variable ("right",other_type) in
  let relation = make_variable ("R",relation_type) in
  let goal = make_iterated_forall ([left;relation;right],make_equation (
    make_applications (derived,[relation;left;right]),make_applications (constant,[relation;left;right]))) in
  let rules = rules @ equations @ Datatype.distinct datatype @ datatype.injective in
  let cases (goal : Tactics.goal) =
    let arguments = snd (strip_applications (left_side goal.w)) in
    let right = Internal_error.nth arguments 2 in
    let at_right = instantiate_type_variables (type_match datatype.ty (type_of right) []) datatype.cases in
    Tactics.strip_assume_tac (Logic.specialise right at_right) goal in
  let predicate = let value,body = destruct_forall goal in make_abstraction (value,body) in
  (* Both lifts relate a nested argument by its container's public relation
     lift, of the derived lift and of the existing one respectively, which
     agree as the two lifts agree on its members. *)
  let agreements goal = Tactics.every (List.filter_map (fun ((nesting : Datatype_registry.nesting),u,members) ->
    Option.map (fun (lift : Datatype_registry.relation) ->
      let other_type = Datatype.argument_type other_type (Datatype.Nested nesting) in
      let other = variant (free_variables (conclusion members)) (make_variable ("other",other_type)) in
      let lifted by = make_application (by,relation) in
      let related by = left_side (conclusion (Logic.specialise_matching_list [lifted by;u;other] lift.related_law)) in
      (* A composite's lift is a lambda: its laws agree up to beta. *)
      let weaken by by' fact =
        let mono = Logic.specialise_matching_list [lifted by;lifted by';u;other] lift.related_mono_member in
        let premise,_ = destruct_implication (conclusion mono) in
        Conversion_proof.by_normal (related by')
          (Container_proof.discharge_premise (Container_proof.discharge_premise mono (Container_proof.derive [members] premise)) fact) in
      let equal = Logic.prove_iff (related derived) (related constant) (weaken derived constant) (weaken constant derived) in
      Tactics.assume_tac (normal (Logic.generalise_list [relation;other] equal))) (Result.to_option nesting.relation))
    (nested_hypotheses datatype predicate goal)) goal in
  let laws = List.concat_map (fun (nesting : Datatype_registry.nesting) ->
    Option.to_list (Option.map (fun (lift : Datatype_registry.relation) -> lift.related_mono_member) (Result.to_option nesting.relation)))
    (nestings datatype) in
  let proof = prove ~operation:"relator" goal (datatype.induct :: datatype.cases :: rules @ laws) Tactics.(
    Datatype.induction_tactic datatype >> repeat conj_tac >> repeat (gen_tac <|> disch_then strip_assume_tac) >>
    agreements >> cases >> compute rules >> eq_tac >> Iprover.iprover ~depth:8 (symmetry datatype)) in
  Logic.generalise_list [relation;left;right] (Logic.specialise_list [left;relation;right] proof)

let relation (datatype : Datatype.t) (c : Container.presentation) ~constant ~equations ~same ~different ~fields =
  let relation_type,rest = destruct_function_type (type_of constant) in
  let value_type,rest = destruct_function_type rest in
  let other_type,_ = destruct_function_type rest in
  if not (type_equal value_type c.value_type) then
    invalid_arg "container compatibility: a relation lift must relate values of the container";
  let left = make_variable ("left",value_type) and right = make_variable ("right",other_type) in
  let relation = make_variable ("R",relation_type) in
  let goal = make_iterated_forall ([left;relation;right],make_equation (
    make_applications (constant,[relation;left;right]),Container.related c relation left right)) in
  let reversed law =
    let variables,law = Logic.specialise_all_variables [] law in
    Logic.generalise_list variables (sym law) in
  let fields = List.map reversed fields in
  let rules = equations @ Datatype.distinct datatype @ datatype.injective in
  let cases (goal : Tactics.goal) =
    let arguments = snd (strip_applications (left_side goal.w)) in
    let right = Internal_error.nth arguments 2 in
    let at_right = instantiate_type_variables (type_match datatype.ty (type_of right) []) datatype.cases in
    Tactics.strip_assume_tac (Logic.specialise right at_right) goal in
  (* The container's relation on the two constructors becomes their
     components' relations, and each field's that of its layer; the lift's
     equations then compute the other side, the induction hypotheses
     reading the children's lifts back as the container's relation. *)
  let proof = prove ~operation:"relation lift" goal (datatype.induct :: datatype.cases :: rules @ same @ different @ fields)
      Tactics.(Datatype.induction_tactic datatype >> repeat conj_tac >> repeat (gen_tac <|> disch_then strip_assume_tac) >>
        cases >> assum_list (fun assumptions -> pure_rewrite_tac assumptions) >> pure_rewrite_tac (same @ different) >> pure_rewrite_tac fields >>
        conv_tac beta_normalise_conversion >> compute rules >> eq_tac >> Iprover.iprover ~depth:8 (symmetry datatype)) in
  Logic.generalise_list [relation;left;right] (Logic.specialise_list [left;relation;right] proof)

let relator_monotone ?(fields = []) (datatype : Datatype.t) ~derived ~rules ~constant ~compatible =
  let relation_type,rest = destruct_function_type (type_of derived) in
  let _,rest = destruct_function_type rest in
  let other_type,_ = destruct_function_type rest in
  let element,target = destruct_function_type relation_type in
  let target,_ = destruct_function_type target in
  let r = make_variable ("R",relation_type) and s = make_variable ("S",relation_type) in
  let left = make_variable ("left",datatype.ty) and right = make_variable ("right",other_type) in
  let x = make_variable ("x",element) and y = make_variable ("y",target) in
  let stronger = make_iterated_forall ([x;y],make_implication (make_applications (r,[x;y]),make_applications (s,[x;y]))) in
  let mono relator = make_forall (right,make_implication (
    make_applications (relator,[r;left;right]),make_applications (relator,[s;left;right]))) in
  (* The derived lift, by structural induction with both relations fixed:
     each constructor relates its live fields by [R], hence by [S], and its
     children by the lift, hence, by the induction hypotheses, by the lift
     of [S]. *)
  let goal = make_forall (left,make_implication (stronger,mono derived)) in
  let predicate = let value,body = destruct_forall goal in make_abstraction (value,body) in
  (* A nested argument's children related by the lift of [R] are related
     by that of [S], by the induction hypothesis on its members and the
     monotonicity of its container's lift on members. *)
  let nested (goal : Tactics.goal) = match List.find_opt (fun (_,fact) -> alpha_equal (conclusion fact) stronger) goal.asl with
    | None -> []
    | Some (_,premise) -> List.filter_map (fun ((nesting : Datatype_registry.nesting),u,members) ->
        Option.map (fun (lift : Datatype_registry.relation) ->
          let other_type = Datatype.argument_type other_type (Datatype.Nested nesting) in
          let other = variant (free_variables (conclusion members)) (make_variable ("other",other_type)) in
          let law = Logic.specialise_matching_list [make_application (derived,r);make_application (derived,s);u;other]
              lift.related_mono_member in
          let condition,_ = destruct_implication (conclusion law) in
          let pointwise = Container_proof.derive [members;premise] condition in
          Logic.generalise other (Container_proof.discharge_premise law pointwise)) (Result.to_option nesting.relation))
        (nested_hypotheses datatype predicate goal) in
  let laws = List.concat_map (fun (nesting : Datatype_registry.nesting) ->
    Option.to_list (Option.map (fun (lift : Datatype_registry.relation) -> lift.related_mono_member) (Result.to_option nesting.relation)))
    (nestings datatype) in
  let derived_mono = prove ~operation:"relator monotonicity" goal (datatype.induct :: rules @ laws) Tactics.(
    Datatype.induction_tactic datatype >> repeat conj_tac >> rewrite_tac rules >>
    conv_tac beta_normalise_conversion >> repeat (gen_tac <|> disch_then strip_assume_tac) >>
    (fun goal -> assum_list (fun assumptions -> Iprover.iprover ~depth:8 (fields @ nested goal @ assumptions)) goal)) in
  let derived_mono = Logic.modus_ponens (Logic.specialise left derived_mono) (assumption stronger) in
  let proof = Rewrite.pure_rewrite_rule [compatible] derived_mono in
  if not (alpha_equal (conclusion proof) (mono constant)) then
    invalid_arg "container compatibility: the compatibility law does not relate the derived lift to the existing one";
  let held = Logic.modus_ponens (Logic.specialise right proof) (assumption (make_applications (constant,[r;left;right]))) in
  Logic.generalise_list [r;s;left;right]
    (Logic.discharge stronger (Logic.discharge (make_applications (constant,[r;left;right])) held))

(* Prove [∀value. lhs value = rhs value] by structural induction, computing
   both sides with [rules] and the induction hypotheses and closing each
   constructor case by intuitionistic search with [facts]. *)
let by_structural_cases ?(nested = fun _ -> []) ?(laws = []) (datatype : Datatype.t) ~operation goal ~rules ~facts =
  prove ~operation goal (datatype.induct :: rules @ facts @ laws) Tactics.(
    Datatype.induction_tactic datatype >> repeat conj_tac >> repeat (gen_tac <|> disch_then strip_assume_tac) >>
    assum_list (fun assumptions -> rewrite_tac (assumptions @ rules)) >> conv_tac beta_normalise_conversion >>
    eq_tac >> (fun goal -> Iprover.iprover ~depth:8 (facts @ nested goal) goal))

let member datatype (c : Container.presentation) ~rules ~fields ~constant ~equations =
  if not (type_equal (type_of constant) (make_function_type (c.parameter,make_function_type (c.value_type,prop_type)))) then
    invalid_arg "container compatibility: an existing membership must test an element against a datatype value";
  let value = make_variable ("value",c.value_type) and y = make_variable ("y",c.parameter) in
  let goal = make_forall (value,make_equation (make_applications (constant,[y;value]),Container.member c y value)) in
  let position = make_variable ("position",c.position_type) in
  let predicate = let value,body = destruct_forall goal in make_abstraction (value,body) in
  (* A value stored in a nested argument's member is stored along a path
     through the member's position, by the induction hypothesis. *)
  let nested goal = List.concat_map (fun ((nesting : Datatype_registry.nesting),u,members) ->
    let f = Container.instantiate [c.value_type,to_type_variable nesting.hole] nesting.container in
    let t = variant (y :: free_variables (conclusion members)) (make_variable ("t",c.value_type)) in
    let i = make_variable ("i",f.presentation.position_type) in
    let member_law = Logic.generalise t (normal (Logic.specialise_matching_list [t;u] nesting.member_law)) in
    let member = left_side (snd (strip_forall (conclusion member_law))) in
    let stored = make_applications (f.presentation.contents,[u;i;t]) in
    let holds = make_applications (constant,[y;t]) and reads = Container.member c y t in
    let forward = make_forall (t,make_implication (member,make_implication (holds,
      make_exists (i,make_conjunction (stored,reads))))) in
    let backward = make_iterated_forall ([i;t],make_implication (stored,make_implication (reads,
      make_conjunction (member,holds)))) in
    let derived = List.map (fun goal -> Container_proof.derive [members;member_law] goal) [forward;backward] in
    List.map Container_proof.curried (match derived, stored_value t (beta_normal stored) with
      | [forward;backward], Some value -> substituted ~i ~t ~value ~stored ~member ~holds ~reads forward backward
      | _ -> derived))
    (nested_hypotheses datatype predicate goal) in
  let laws = List.map (fun (nesting : Datatype_registry.nesting) -> nesting.member_law) (nestings datatype) in
  let proof = if fields = [] || laws <> [] then
      (* A field's members are what its container stores, read both ways
         by the search. *)
      let stored = List.concat_map (fun law ->
          let variables,law = Logic.specialise_all_variables [] (normal law) in
          let forward,backward = Logic.equality_implication_rule law in
          List.map (fun direction -> Container_proof.curried (Logic.generalise_list variables direction)) [forward;backward])
          fields in
      by_structural_cases ~nested ~laws datatype ~operation:"membership" goal ~rules:(equations @ rules)
        ~facts:(Logic.generalise position (reflexive position) :: stored)
    else
      (* A constructor stores what its fields' layers store at their own
         positions: once the simplifier has distributed the positions over
         the fields, each field's stored values are its membership. *)
      let stored = List.map (fun law ->
          let variables,law = Logic.specialise_all_variables [] law in
          Logic.generalise_list variables (sym (conversion_rule beta_normalise_conversion law))) fields in
      let rules = equations @ rules in
      prove ~operation:"membership" goal (datatype.induct :: rules @ stored) Tactics.(
        Datatype.induction_tactic datatype >> repeat conj_tac >> repeat (gen_tac <|> disch_then strip_assume_tac) >>
        assum_list (fun assumptions -> rewrite_tac (assumptions @ rules)) >> conv_tac beta_normalise_conversion >>
        Simp.simp_tac_ss Simp.basic_ss >> rewrite_tac stored >> conv_tac beta_normalise_conversion >>
        Simp.simp_tac_ss Simp.basic_ss) in
  Logic.generalise_list [y;value] (Logic.specialise value proof)

let every ?(fields = []) datatype (c : Container.presentation) ~every ~member ~every_equations ~member_equations =
  let predicate_type = make_function_type (c.parameter,prop_type) in
  if not (type_equal (type_of every) (make_function_type (predicate_type,make_function_type (c.value_type,prop_type)))) then
    invalid_arg "container compatibility: an existing universal predicate must test a predicate against a datatype value";
  let value = make_variable ("value",c.value_type) and y = make_variable ("y",c.parameter) in
  let predicate = make_variable ("P",predicate_type) in
  let goal = make_forall (value,make_equation (make_applications (every,[predicate;value]),
      make_forall (y,make_implication (make_applications (member,[y;value]),make_application (predicate,y))))) in
  (* Stored values equal to one another satisfy the predicate together. *)
  let a = make_variable ("a",c.parameter) and b = make_variable ("b",c.parameter) in
  let equal = make_equation (a,b) and at x = make_application (predicate,x) in
  let congruence = apply_to_term predicate (assumption equal) in
  let transport = [
    Logic.generalise_list [a;b] (Logic.discharge equal (Logic.discharge (at b) (equality_modus_ponens (sym congruence) (assumption (at b)))));
    Logic.generalise_list [a;b] (Logic.discharge equal (Logic.discharge (at a) (equality_modus_ponens congruence (assumption (at a)))))] in
  let induction = let value,body = destruct_forall goal in make_abstraction (value,body) in
  (* A nested argument's members all satisfy the universal predicate
     exactly when the values they hold all satisfy the predicate, by the
     induction hypothesis. *)
  let nested goal = List.concat_map (fun ((nesting : Datatype_registry.nesting),u,members) ->
    let t = variant (free_variables (conclusion members)) (make_variable ("t",c.value_type)) in
    let law = normal (Logic.specialise_matching_list [make_application (every,predicate);u] nesting.every_member) in
    let holds = left_side (conclusion law) in
    let member_law = normal (Logic.specialise_matching_list [t;u] nesting.member_law) in
    let stored = left_side (conclusion member_law) in
    let below = make_forall (t,make_implication (stored,
      make_forall (y,make_implication (make_applications (member,[y;t]),make_application (predicate,y))))) in
    [Container_proof.derive [members;law] (make_implication (holds,below));
     Container_proof.derive [members;law] (make_implication (below,holds))])
    (nested_hypotheses datatype induction goal) in
  let laws = List.concat_map (fun (nesting : Datatype_registry.nesting) -> [nesting.every_member;nesting.member_law])
      (nestings datatype) in
  (* A field's universal predicate holds when its predicate holds of the
     field's members: rewritten so, a constructor's universal predicate and
     membership meet as a conjunction and a disjunction of the fields'
     members. A field whose universal predicate does not stay applied to
     it, as a fixed field's [⊤] or a direct field's [P x], is computed by
     the equations themselves. *)
  let fields = List.filter_map (fun law ->
      let law = conversion_rule beta_normalise_conversion law in
      match strip_forall (conclusion law) with
      | variables, body when variables <> [] && is_equation body ->
          let value = List.nth variables (List.length variables - 1) in
          let head, _ = strip_applications (left_side body) in
          if is_constant head && is_free_in value (left_side body) then Some law else None
      | _ -> None) fields in
  (* The fields' laws also rewrite a nested argument's universal
     predicate where its container is a field's, as the goal has it. *)
  let nested = if fields = [] then nested else fun goal -> List.map (fun fact ->
      try Rewrite.pure_rewrite_rule fields fact with Refusal.Refused _ -> fact) (nested goal) in
  let proof = by_structural_cases ~nested ~laws datatype ~operation:"universal predicate" goal
      ~rules:(every_equations @ member_equations @ fields) ~facts:transport in
  Logic.generalise_list [predicate;value] (Logic.specialise value proof)
