[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

let presentation ~tuple:(module Tuple : Tuple.S) ~domain container =
  let c = container.Container.presentation in
  if type_member c.parameter (type_variables domain) then
    Refusal.refuse "container: a function domain cannot contain the live parameter";
  let value_type = make_function_type (domain,c.value_type) in
  let shape_type = make_function_type (domain,c.shape_type) in
  let position_type = Tuple.product_type domain c.position_type in
  let value = make_variable ("value",value_type) and shape = make_variable ("shape",shape_type) in
  let index = make_variable ("index",domain) and position = make_variable ("position",position_type) in
  let x = make_variable ("x",c.parameter) in
  {Container.parameter=c.parameter;value_type;shape_type;position_type;
       shape=make_abstractions ([value;index],make_application (c.shape,make_application (value,index)));
       contents=make_abstractions ([value;position;x],make_applications (c.contents,
         [make_application (value,Tuple.mk_fst position);Tuple.mk_snd position;x]));
       enabled=make_abstractions ([shape;position],make_applications (c.enabled,
         [make_application (shape,Tuple.mk_fst position);Tuple.mk_snd position]))}

let related_equation ~tuple:(module Tuple : Tuple.S) ?target ~domain container =
  let c = container.Container.presentation in
  let p = presentation ~tuple:(module Tuple) ~domain container in
  let target = Option.value target ~default:c.parameter in
  let relation = make_variable ("R",make_function_type (c.parameter,make_function_type (target,prop_type))) in
  let left = make_variable ("left",p.value_type)
  and right = make_variable ("right",substitute_types [target,to_type_variable c.parameter] p.value_type) in
  let index = make_variable ("index",domain) and position = make_variable ("position",p.position_type) in
  let inner_position = make_variable ("inner_position",c.position_type) in
  let x = make_variable ("x",c.parameter) and y = make_variable ("y",target) in
  let lifted = Container.related p relation left right in
  let pointwise = make_forall (index,Container.related c relation (make_application (left,index)) (make_application (right,index))) in
  let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.pure_rewrite_conversion Tuple.rewrites) beta_normalise_conversion) in
  let by_normal = Conversion_proof.by_conversion normalize in
  let shapes,points = conjunct_pair (assumption lifted) in
  let shape_at = beta_rule (apply_to_theorem shapes index) in
  let points_at = conversion_rule normalize (specialise_list [Tuple.mk_pair index inner_position;x;y] points) in
  let inner_lifting = Container.related c relation (make_application (left,index)) (make_application (right,index)) in
  let forward_at = by_normal inner_lifting (conj shape_at (generalise_list [inner_position;x;y] points_at)) in
  let forward = discharge lifted (generalise index forward_at) in
  let shape_at = left_conjunct (specialise index (assumption pointwise)) in
  let shape = abstraction_congruence index shape_at in
  let _,points_at = conjunct_pair (specialise (Tuple.mk_fst position) (assumption pointwise)) in
  let points = specialise_list [Tuple.mk_snd position;x;y] points_at in
  let backward = by_normal lifted (conj shape (generalise_list [position;x;y] points)) in
  let backward = discharge pointwise backward in
  generalise_list [relation;left;right] (implication_antisymmetry_rule forward backward)

let member_equation ~tuple:(module Tuple : Tuple.S) ~domain container =
  let c = container.Container.presentation in
  let p = presentation ~tuple:(module Tuple) ~domain container in
  let y = make_variable ("y",c.parameter) and value = make_variable ("value",p.value_type) in
  let index = make_variable ("index",domain) and position = make_variable ("position",p.position_type) in
  let at index = Container.member c y (make_application (value,index)) in
  let pointwise = make_exists (index,at index) in
  let stored position = make_applications (c.contents,[make_application (value,Tuple.mk_fst position);Tuple.mk_snd position;y]) in
  let whole = make_exists (position,stored position) in
  (* A stored pair position selects an index and a position stored there. *)
  let found = exists (at (Tuple.mk_fst position)) (Tuple.mk_snd position) (assumption (stored position)) in
  let forward = choose position (assumption whole) (exists pointwise (Tuple.mk_fst position) found) in
  let membership = at index in
  let inner_position,inner_stored = destruct_exists membership in
  let pair = Tuple.mk_pair index inner_position in
  let first = Tuple.projection_conversion (Tuple.mk_fst pair) and second = Tuple.projection_conversion (Tuple.mk_snd pair) in
  let projected = application_congruence (application_congruence
      (apply_to_term c.contents (apply_to_term value first)) second) (reflexive y) in
  let backward = choose index (assumption pointwise) (choose inner_position (assumption membership)
      (exists whole pair (equality_modus_ponens (sym projected) (assumption inner_stored)))) in
  let equivalence = implication_antisymmetry_rule (discharge whole forward) (discharge pointwise backward) in
  generalise_list [y;value] (Conversion_proof.by_normal (make_equation (Container.member p y value,pointwise)) equivalence)

let make ~tuple:(module Tuple : Tuple.S) signature ~domain container =
  let c = container.Container.presentation in
  let presentation = presentation ~tuple:(module Tuple) ~domain container in
  let index = make_variable ("index",domain) and position = make_variable ("position",presentation.position_type) in
  let x = make_variable ("x",c.parameter) in
  let prepared = Container.prepare signature presentation in
  let admissibility_goal,representation_goal = Container.obligations prepared in
  let admissibility = Tactics.prove ~bound:(grade container.admissibility) admissibility_goal
      Tactics.(conv_tac beta_normalise_conversion >> Iprover.iprover ~depth:8 [beta_rule container.admissibility]) in
  let shape,body = destruct_forall representation_goal in
  let graph,body = destruct_forall body in
  let condition,unique_goal = destruct_implication body in
  let value,whole = destruct_unique_exists unique_goal in
  let inner_position = make_variable ("position",c.position_type) in
  let graph_at = make_abstractions ([inner_position;x],make_applications (graph,[Tuple.mk_pair index inner_position;x])) in
  let shape_at = make_application (shape,index) in
  let inner_goal = Container.admissible c shape_at graph_at in
  let at_pair = specialise (Tuple.mk_pair index inner_position) (beta_rule (assumption condition)) in
  let at_pair = Rewrite.pure_rewrite_rule Tuple.rewrites at_pair |> beta_rule in
  let inner_admissible = equality_modus_ponens (sym (beta_normalise_conversion inner_goal)) (generalise inner_position at_pair) in
  let inner_unique = modus_ponens (specialise_list [shape_at;graph_at] container.representation) inner_admissible in
  let unique_function = Schemas.unique_skolem [index] (generalise index inner_unique) in
  let _,pointwise = destruct_unique_exists (conclusion unique_function) in
  let function_variable,_ = destruct_unique_exists (conclusion unique_function) in
  let pointwise = substitute [value,to_variable function_variable] pointwise in
  let normalize = then_conversion beta_normalise_conversion (Rewrite.pure_rewrite_conversion [Schemas.eta_ax]) in
  let by_beta expected theorem = equality_modus_ponens (sym (normalize expected)) (conversion_rule normalize theorem) in
  let at_index = conjunct_pair (specialise index (assumption pointwise)) in
  let shapes_equal = Rewrite.pure_rewrite_rule [Schemas.eta_ax] (abstraction_congruence index (fst at_index)) in
  let at_fst = conjunct_pair (specialise (Tuple.mk_fst position) (assumption pointwise)) in
  let contents_equal = beta_rule (apply_to_theorem (apply_to_theorem (snd at_fst) (Tuple.mk_snd position)) x) in
  let contents_equal = Rewrite.pure_rewrite_rule (Tuple.Product.pair_eta :: Tuple.rewrites) contents_equal in
  let contents_equal = Rewrite.pure_rewrite_rule [Schemas.eta_ax]
      (abstraction_congruence position (abstraction_congruence x contents_equal)) in
  let whole_from_pointwise = by_beta whole (conj shapes_equal contents_equal) in
  let whole_parts = conjunct_pair (beta_rule (assumption whole)) in
  let shape_at_index = beta_rule (apply_to_theorem (fst whole_parts) index) in
  let contents_at_pair = beta_rule (apply_to_theorem (apply_to_theorem (snd whole_parts)
      (Tuple.mk_pair index inner_position)) x) in
  let contents_at_pair = Rewrite.pure_rewrite_rule Tuple.rewrites contents_at_pair in
  let contents_at_index = Rewrite.pure_rewrite_rule [Schemas.eta_ax]
      (abstraction_congruence inner_position (abstraction_congruence x contents_at_pair)) in
  let pointwise_from_whole = by_beta pointwise (generalise index (conj shape_at_index contents_at_index)) in
  let equivalent = implication_antisymmetry_rule (discharge whole pointwise_from_whole) (discharge pointwise whole_from_pointwise) in
  let predicates_equal = abstraction_congruence value equivalent in
  let quantifier = fst (destruct_application unique_goal) in
  let equal_unique = apply_to_term quantifier predicates_equal in
  let representation = equality_modus_ponens (sym equal_unique) unique_function in
  let representation = generalise_list [shape;graph] (discharge condition representation) in
  Container.certify signature prepared admissibility representation
