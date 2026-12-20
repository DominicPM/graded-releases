[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic
include Container_certificate

let realisation_from_inclusion (c : presentation) admissibility =
  let value = make_variable ("value",c.value_type) and shape = make_variable ("shape",c.shape_type) in
  let graph = make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type))) in
  let position = make_variable ("position",c.position_type) and x = make_variable ("x",c.parameter)
  and y = make_variable ("y",c.parameter) in
  let contents = make_application (c.contents,value) in
  let at graph element = make_applications (graph,[position;element]) in
  let shape_equal = make_equation (make_application (c.shape,value),shape) in
  let supplied = admissible c shape graph in
  let inclusion = make_iterated_forall ([position;x],make_implication (at contents x,at graph x)) in
  let condition = make_conjunction (shape_equal,make_conjunction (supplied,inclusion)) in
  let shape_equal,rest = Logic.conjunct_pair (assumption condition) in
  let supplied,inclusion = Logic.conjunct_pair rest in
  let actual = Logic.specialise position (Logic.specialise value admissibility) in
  let supplied = Logic.specialise position supplied in
  let enabled = apply_to_theorem (apply_to_term c.enabled shape_equal) position in
  let domains = transitivity (Logic.left_conjunct actual) (transitivity enabled (sym (Logic.left_conjunct supplied))) in
  let forward = Logic.modus_ponens (Logic.specialise_list [position;x] inclusion) (assumption (at contents x)) in
  let members = Logic.simple_exists x (assumption (at graph x)) in
  let actual_members = equality_modus_ponens (sym domains) members in
  let included = Logic.modus_ponens (Logic.specialise_list [position;y] inclusion) (assumption (at contents y)) in
  let equal = Logic.modus_ponens (Logic.specialise_list [x;y] (Logic.right_conjunct supplied))
      (Logic.conj (assumption (at graph x)) included) in
  let backward = equality_modus_ponens (sym (apply_to_term (make_application (contents,position)) equal)) (assumption (at contents y)) in
  let backward = Logic.choose y actual_members backward in
  let point = Logic.implication_antisymmetry_rule (discharge (at contents x) forward) (discharge (at graph x) backward) in
  let normalize = Conversion_proof.beta_eta in
  let equal = conversion_rule normalize (abstraction_congruence position (abstraction_congruence x point)) in
  let equal = equality_modus_ponens (sym (normalize (make_equation (contents,graph)))) equal in
  Logic.generalise_list [value;shape;graph] (discharge condition equal)

let representation_from_existence (c : presentation) ~existence ~separating =
  let avoid = context existence @ context separating @ free_variables_of_list [c.shape;c.contents;c.enabled] in
  let shape = variant avoid (make_variable ("shape",c.shape_type)) in
  let graph = variant (shape :: avoid) (make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type)))) in
  let left = variant (shape :: graph :: avoid) (make_variable ("left",c.value_type)) in
  let right = variant (left :: shape :: graph :: avoid) (make_variable ("right",c.value_type)) in
  let property value = make_conjunction (make_equation (make_application (c.shape,value),shape),make_equation (make_application (c.contents,value),graph)) in
  let both = make_conjunction (property left,property right) in
  let first,second = conjunct_pair (assumption both) in
  let same_shape = transitivity (left_conjunct first) (sym (left_conjunct second)) in
  let same_contents = transitivity (right_conjunct first) (sym (right_conjunct second)) in
  let equal = modus_ponens (specialise_list [left;right] separating) (conj same_shape same_contents) in
  let uniqueness = generalise_list [left;right] (discharge both equal) in
  let condition = admissible c shape graph in
  let existence = modus_ponens (specialise_list [shape;graph] existence) (assumption condition) in
  generalise_list [shape;graph] (discharge condition (uexists_intro existence uniqueness))

let related_mono (presentation : presentation) =
  let relation_type = make_function_type (presentation.parameter,make_function_type (presentation.parameter,prop_type)) in
  let r = make_variable ("R",relation_type) and s = make_variable ("S",relation_type) in
  let left = make_variable ("left",presentation.value_type) and right = make_variable ("right",presentation.value_type) in
  let x = make_variable ("x",presentation.parameter) and y = make_variable ("y",presentation.parameter) in
  let strengthening = make_iterated_forall ([x;y],make_implication (make_applications (r,[x;y]),make_applications (s,[x;y]))) in
  let source = related presentation r left right and target = related presentation s left right in
  let shape,points = conjunct_pair (assumption source) in
  let variables,body = strip_forall (snd (destruct_conjunction target)) in
  let premise,_ = destruct_implication body in
  let value_x,value_y = match variables with [_;x;y] -> x,y | _ -> assert false in
  let original = modus_ponens (specialise_list variables points) (assumption premise) in
  let strengthened = modus_ponens (specialise_list [value_x;value_y] (assumption strengthening)) original in
  let points = generalise_list variables (discharge premise strengthened) in
  generalise_list [r;s;left;right] (discharge strengthening (discharge source (conj shape points)))

(* The relation, left and right values of a relation lift from the live
   parameter to [target], the parameter itself by default. *)
let relation_operands ?target (c : presentation) =
  let target = Option.value target ~default:c.parameter in
  make_variable ("R",make_function_type (c.parameter,make_function_type (target,prop_type))),
  make_variable ("left",c.value_type),make_variable ("right",(at_element c target).value_type),target

let identity_related ~unit ?target container =
  let c = container.presentation in
  let relation,left,right,target = relation_operands ?target c in
  let lifted = related c relation left right in
  let original = make_applications (relation,[left;right]) in
  let point = beta_rule (specialise_list [unit;left;right] (right_conjunct (assumption lifted))) in
  let forward = discharge lifted (modus_ponens point (conj (reflexive left) (reflexive right))) in
  let position = make_variable ("position",c.position_type) and x = make_variable ("x",c.parameter) and y = make_variable ("y",target) in
  let matching = make_conjunction (make_equation (x,left),make_equation (y,right)) in
  let first,second = conjunct_pair (assumption matching) in
  let equality = application_congruence (apply_to_term relation first) second in
  let point = equality_modus_ponens (sym equality) (assumption original) in
  let points = generalise_list [position;x;y] (discharge matching point) in
  let shape,_ = destruct_conjunction lifted in
  let shape_value = right_side (conclusion (beta_normalise_conversion (left_side shape))) in
  let by_beta expected theorem = equality_modus_ponens (sym (beta_normalise_conversion expected)) (beta_rule theorem) in
  let shape = by_beta shape (reflexive shape_value) in
  let backward = discharge original (by_beta lifted (conj shape points)) in
  generalise_list [relation;left;right] (implication_antisymmetry_rule forward backward)

let constant_related ?target container =
  let c = container.presentation in
  let relation,left,right,target = relation_operands ?target c in
  let lifted = related c relation left right and equal = make_equation (left,right) in
  let forward = discharge lifted (beta_rule (left_conjunct (assumption lifted))) in
  let position = make_variable ("position",c.position_type) and x = make_variable ("x",c.parameter) and y = make_variable ("y",target) in
  let impossible = make_conjunction (falsity_term,falsity_term) in
  let point = contradiction (make_applications (relation,[x;y])) (left_conjunct (assumption impossible)) in
  let points = generalise_list [position;x;y] (discharge impossible point) in
  let by_beta expected theorem = equality_modus_ponens (sym (beta_normalise_conversion expected)) (beta_rule theorem) in
  let backward = discharge equal (by_beta lifted (conj (assumption equal) points)) in
  generalise_list [relation;left;right] (implication_antisymmetry_rule forward backward)

(* The single position of the identity container stores the value itself. *)
let identity_member ~unit container =
  let c = container.presentation in
  let y = make_variable ("y",c.parameter) and value = make_variable ("value",c.value_type) in
  let membership = member c y value and equal = make_equation (y,value) in
  let position,stored = destruct_exists membership in
  let forward = choose position (assumption membership) (Conversion_proof.by_normal equal (assumption stored)) in
  let backward = exists membership unit
      (Conversion_proof.by_normal (substitute [unit,to_variable position] stored) (assumption equal)) in
  generalise_list [y;value] (implication_antisymmetry_rule (discharge membership forward) (discharge equal backward))

let constant_member container =
  let c = container.presentation in
  let y = make_variable ("y",c.parameter) and value = make_variable ("value",c.value_type) in
  let membership = member c y value in
  let position,stored = destruct_exists membership in
  let forward = choose position (assumption membership) (Conversion_proof.by_normal falsity_term (assumption stored)) in
  let backward = contradiction membership (assumption falsity_term) in
  generalise_list [y;value] (implication_antisymmetry_rule (discharge membership forward) (discharge falsity_term backward))

let separating container =
  let p = container.presentation in
  let left = make_variable ("left",p.value_type) and right = make_variable ("right",p.value_type) in
  let shape value = make_application (p.shape,value) and contents value = make_application (p.contents,value) in
  let hypothesis = make_conjunction (make_equation (shape left,shape right),make_equation (contents left,contents right)) in
  let shapes,graphs = conjunct_pair (assumption hypothesis) in
  let unique = modus_ponens (specialise_list [shape left;contents left] container.representation)
      (specialise left container.admissibility) in
  let left_member = conj (reflexive (shape left)) (reflexive (contents left)) in
  let right_member = conj (sym shapes) (sym graphs) in
  let equal = modus_ponens (specialise_list [left;right] (uniqueness unique))
      (beta_rule (conj left_member right_member)) in
  generalise_list [left;right] (discharge hypothesis equal)

let map_unique container f value =
  let p = container.presentation in
  let source,target = destruct_function_type (type_of f) in
  if not (type_equal source p.parameter && type_equal (type_of value) p.value_type) then
    Refusal.refuse "container: mapping function or value has the wrong type";
  let target_container = instantiate [target,to_type_variable p.parameter] container in
  let avoid = free_variables f @ free_variables value in
  let position = variant avoid (make_variable ("position",p.position_type)) in
  let x = variant (position :: avoid) (make_variable ("x",source)) in
  let y = variant (x :: position :: avoid) (make_variable ("y",target)) in
  let graph = make_abstractions ([position;y],make_exists (x,make_conjunction (
    make_applications (p.contents,[value;position;x]),make_equation (y,make_application (f,x))))) in
  let shape = make_application (p.shape,value) in
  let statement = admissible target_container.presentation shape graph in
  (* Transport the certified graph directly. No factor's shape, enabling
     predicate or contents relation needs to be unfolded or searched. *)
  let normalize term = right_side (conclusion (beta_normalise_conversion term)) in
  let normalized = beta_normalise_conversion statement in
  let position,properties = destruct_forall (right_side (conclusion normalized)) in
  let domain_goal,unique_goal = destruct_conjunction properties in
  let image_exists,enabled = destruct_equation domain_goal in
  let source_domain,source_unique = conjunct_pair
      (specialise position (beta_rule (specialise value container.admissibility))) in
  let source_exists = left_side (conclusion source_domain) in
  let image,image_property = destruct_exists image_exists in
  let witness,witness_property = destruct_exists image_property in
  let source_member = left_conjunct (assumption witness_property) in
  let source_present = exists source_exists witness source_member in
  let enabled_proof = equality_modus_ponens source_domain source_present in
  let forward = discharge image_exists
      (choose image (assumption image_exists)
        (choose witness (assumption image_property) enabled_proof)) in
  let witness,source_property = destruct_exists source_exists in
  let image = normalize (make_application (f,witness)) in
  let image_property = normalize (make_applications (graph,[position;image])) in
  let image_member = exists image_property witness
      (conj (assumption source_property) (reflexive image)) in
  let backward = discharge enabled
      (choose witness (equality_modus_ponens (sym source_domain) (assumption enabled))
        (exists image_exists image image_member)) in
  let domain = implication_antisymmetry_rule forward backward in
  let left,rest = destruct_forall unique_goal in
  let right,body = destruct_forall rest in
  let both,_ = destruct_implication body in
  let left_graph,right_graph = conjunct_pair (assumption both) in
  let avoid = left :: right :: position :: free_variables statement in
  let a = variant avoid (make_variable ("source_left",source)) in
  let b = variant (a :: avoid) (make_variable ("source_right",source)) in
  let graph_member graph witness =
    let variable,body = destruct_exists (conclusion graph) in
    assumption (substitute [witness,to_variable variable] body) in
  let left_member = graph_member left_graph a and right_member = graph_member right_graph b in
  let same = modus_ponens (specialise_list [a;b] source_unique)
      (conj (left_conjunct left_member) (left_conjunct right_member)) in
  let image_same = beta_rule (apply_to_term f same) in
  let equal = transitivity (right_conjunct left_member) (transitivity image_same (sym (right_conjunct right_member))) in
  let equal = choose a left_graph (choose b right_graph equal) in
  let unique = generalise_list [left;right] (discharge both equal) in
  let admissibility = equality_modus_ponens (sym normalized) (generalise position (conj domain unique)) in
  modus_ponens (specialise_list [shape;graph] target_container.representation) admissibility

let identity signature ~unit ~unit_unique ~parameter =
  let unit_type = type_of unit in
  let value = make_variable ("value",parameter) and x = make_variable ("x",parameter) in
  let position = make_variable ("position",unit_type) and shape = make_variable ("shape",unit_type) in
  let prepared = prepare signature
      {parameter;value_type=parameter;shape_type=unit_type;position_type=unit_type;
       shape=make_abstraction (value,unit);contents=make_abstractions ([value;position;x],make_equation (x,value));
       enabled=make_abstractions ([shape;position],truth_term)} in
  let admissibility_goal,representation_goal = obligations prepared in
  let bound = World.join (grade unit_unique) (term_support admissibility_goal) in
  let admissibility = Tactics.prove ~bound admissibility_goal
      Tactics.(conv_tac beta_normalise_conversion >> Iprover.iprover []) in
  let s,body = destruct_forall representation_goal in
  let graph,body = destruct_forall body in
  let condition,unique_goal = destruct_implication body in
  let v,property = destruct_unique_exists unique_goal in
  let at p x = make_applications (graph,[p;x]) in
  let at_unit = beta_rule (specialise unit (assumption condition)) in
  let inhabited = equality_modus_ponens (sym (left_conjunct at_unit)) truth in
  let single = right_conjunct at_unit in
  let chosen = assumption (at unit v) in
  let at_position = apply_to_theorem (apply_to_term graph (specialise position unit_unique)) x in
  let equality = make_equation (x,v) in
  let forward =
    let at_value = apply_to_term (make_application (graph,unit)) (assumption equality) in
    equality_modus_ponens (sym (transitivity at_position at_value)) chosen in
  let backward = modus_ponens (specialise_list [x;v] single)
      (conj (equality_modus_ponens at_position (assumption (at position x))) chosen) in
  let pointwise = implication_antisymmetry_rule (discharge equality forward) (discharge (at position x) backward) in
  let contents_equal = Rewrite.pure_rewrite_rule [Schemas.eta_ax]
      (abstraction_congruence position (abstraction_congruence x pointwise)) in
  let by_beta expected theorem = equality_modus_ponens (sym (beta_normalise_conversion expected)) (conversion_rule beta_normalise_conversion theorem) in
  let member = by_beta property (conj (sym (specialise s unit_unique)) contents_equal) in
  let existence = choose v inhabited (exists (make_exists (v,property)) v member) in
  let a = variant [v;graph;s] (make_variable ("a",parameter)) in
  let b = variant [a;v;graph;s] (make_variable ("b",parameter)) in
  let both = make_conjunction (substitute [a,to_variable v] property,substitute [b,to_variable v] property) in
  let first,second = conjunct_pair (assumption both) in
  let same = transitivity (right_conjunct first) (sym (right_conjunct second)) in
  let same = beta_rule (apply_to_theorem (apply_to_theorem same unit) a) in
  let equal = equality_modus_ponens same (reflexive a) in
  let unique = generalise_list [a;b] (discharge both equal) in
  let representation = generalise_list [s;graph] (discharge condition (uexists_intro existence unique)) in
  certify signature prepared admissibility representation

let constant signature ~position_type ~parameter value_type =
  if type_member parameter (type_variables value_type) then
    Refusal.refuse "container: a constant field cannot contain the live parameter";
  let value = make_variable ("value",value_type) and shape = make_variable ("shape",value_type) in
  let position = make_variable ("position",position_type) and x = make_variable ("x",parameter) in
  let prepared = prepare signature
      {parameter;value_type;shape_type=value_type;position_type;
       shape=make_abstraction (value,value);contents=make_abstractions ([value;position;x],falsity_term);
       enabled=make_abstractions ([shape;position],falsity_term)} in
  let admissibility_goal,representation_goal = obligations prepared in
  let admissibility = Tactics.prove ~bound:(term_support admissibility_goal) admissibility_goal
      Tactics.(conv_tac beta_normalise_conversion >> Iprover.iprover []) in
  let shape,body = destruct_forall representation_goal in
  let graph,body = destruct_forall body in
  let condition,unique_goal = destruct_implication body in
  let value,property = destruct_unique_exists unique_goal in
  let at = make_applications (graph,[position;x]) in
  let no_content_goal = make_implication (condition,make_iterated_forall ([position;x],make_negation at)) in
  let no_content = Tactics.prove ~bound:(term_support no_content_goal) no_content_goal
      Tactics.(conv_tac beta_normalise_conversion >> Iprover.iprover []) in
  let empty = to_equals_falsity (specialise_list [position;x] (modus_ponens no_content (assumption condition))) in
  let graph_empty = Rewrite.pure_rewrite_rule [Schemas.eta_ax] (abstraction_congruence position (abstraction_congruence x empty)) in
  let member = conj (reflexive shape) (sym graph_empty) in
  let expected = substitute [shape,to_variable value] property in
  let member = equality_modus_ponens (sym (beta_normalise_conversion expected)) member in
  let existence = exists (make_exists (value,property)) shape member in
  let other = variant [value;shape;graph] (make_variable ("other",value_type)) in
  let both = make_conjunction (property,substitute [other,to_variable value] property) in
  let first,second = conjunct_pair (assumption both) in
  let uniqueness = generalise_list [value;other] (discharge both
      (transitivity (beta_rule (left_conjunct first)) (sym (beta_rule (left_conjunct second))))) in
  let representation = generalise_list [shape;graph] (discharge condition (uexists_intro existence uniqueness)) in
  certify signature prepared admissibility representation

let generic_law theorem =
  let statements = List.concat_map (fun container -> [conclusion container.admissibility;conclusion container.representation])
      [generic_certificate;generic_target_certificate] in
  generalise_list [generic.shape;generic.contents;generic.enabled;generic_target.shape;generic_target.contents]
    (List.fold_right discharge statements theorem)

(* The instance of a closed generic law at [container], at its instance
   with element type [target], and, for a law over {!generic_final} too,
   whose operations it quantifies first, at the instance with element type
   [final]. *)
let instantiate_generic container ~target ?final law =
  let c = container.presentation in
  let target_container = instantiate [target,to_type_variable c.parameter] container in
  let t = target_container.presentation in
  let finals,leading = match final with
    | None -> [],[]
    | Some final ->
        let u = (instantiate [final,to_type_variable c.parameter] container).presentation in
        [u.value_type,to_type_variable generic_final.value_type;final,to_type_variable generic_final.parameter],
        [u.shape;u.contents] in
  let law = instantiate_type_variables
      ([c.value_type,to_type_variable generic.value_type;t.value_type,to_type_variable generic_target.value_type;
        c.shape_type,to_type_variable generic.shape_type;c.position_type,to_type_variable generic.position_type;
        c.parameter,to_type_variable generic.parameter;target,to_type_variable generic_target.parameter] @ finals) law in
  List.fold_left Container_proof.discharge_premise
    (specialise_list (leading @ [c.shape;c.contents;c.enabled;t.shape;t.contents]) law)
    [container.admissibility;container.representation;target_container.admissibility;target_container.representation]

let instantiate_law container ~target law = instantiate_generic container ~target law

(* Admissibility at a value as three rules: stored values sit at enabled
   positions, enabled positions store a value, and that value is unique. *)
let admissibility_rules certificate value =
  let positions,law = specialise_all_variables [] (specialise value certificate.admissibility) in
  let into,onto = equality_implication_rule (left_conjunct law) in
  let into,onto,functional = generalise_list positions into,generalise_list positions onto,
    generalise_list positions (right_conjunct law) in
  into,onto,functional

(* [⊢ ∀position. enabled left position ⇒ enabled right position] from an
   equation [left = right] between two shapes. *)
let enabled_transfer (presentation : presentation) shapes =
  let position = variant (free_variables_of_list (conclusion shapes :: hypotheses shapes))
      (make_variable ("position",presentation.position_type)) in
  generalise position (fst (equality_implication_rule
    (apply_to_theorem (apply_to_term presentation.enabled shapes) position)))

(* A graph is admissible at a shape when its domain is the enabled positions,
   searched from [domain], and it is [functional], a proof of
   [∀position x y. graph position x ∧ graph position y ⇒ x = y]. *)
let admissible_by ?opaque (presentation : presentation) shape graph ~domain ~functional =
  let avoid = free_variables shape @ free_variables graph in
  let position = variant avoid (make_variable ("position",presentation.position_type)) in
  let x = variant (position :: avoid) (make_variable ("x",presentation.parameter)) in
  let stored = make_exists (x,make_applications (graph,[position;x]))
  and enabled = make_applications (presentation.enabled,[shape;position]) in
  let forward = Container_proof.derive ?opaque domain (make_implication (stored,enabled))
  and backward = Container_proof.derive ?opaque domain (make_implication (enabled,stored)) in
  Conversion_proof.by_normal (admissible presentation shape graph)
    (generalise position (conj (implication_antisymmetry_rule forward backward) (specialise position functional)))

(* [⊢ ∀position x. contents first position x ⇒ contents second position x]
   for two values of equal shape, given [same] identifying a value stored in
   [first] with one stored in [second] at the same position. *)
let included certificate first second ~shapes ~same =
  let c = certificate.presentation in
  let position = make_variable ("position",c.position_type) and x = make_variable ("x",c.parameter) in
  let y = variant [x] x in
  let at value element = make_applications (c.contents,[value;position;element]) in
  let into,_,_ = admissibility_rules certificate first and _,onto,_ = admissibility_rules certificate second in
  let present = assumption (at first x) in
  let enabled = modus_ponens (specialise position (enabled_transfer c shapes))
      (modus_ponens (specialise position into) (simple_exists x present)) in
  let other = assumption (at second y) in
  let moved = choose y (modus_ponens (specialise position onto) enabled)
      (substitution_rule [sym (same position x y present other)] other) in
  generalise_list [position;x] (discharge (at first x) moved)

let relate_unique_law = Deferred.defer (fun () ->
  let s = generic and t = generic_target in
  let relation = make_variable ("G",make_function_type (s.parameter,make_function_type (t.parameter,prop_type))) in
  let value = make_variable ("value",s.value_type) in
  let position = make_variable ("position",s.position_type) and x = make_variable ("x",s.parameter)
  and y = make_variable ("y",t.parameter) in
  let x' = variant [x] x and y' = variant [y] y in
  let source_at element = make_applications (s.contents,[value;position;element]) in
  let relates a b = make_applications (relation,[a;b]) in
  let functional = make_iterated_forall ([position;x],make_implication (source_at x,make_unique_exists (y,relates x y))) in
  let at = undischarge (specialise_list [position;x] (assumption functional)) in
  let images = generalise_list [position;x] (discharge (source_at x) (existence at)) in
  let unique = generalise_list [position;x] (discharge (source_at x) (uniqueness at)) in
  let into,onto,stored_unique = admissibility_rules generic_certificate value in
  let unique_image a b stored related_a related_b =
    modus_ponens (specialise_list [a;b] (modus_ponens (specialise_list [position;x] unique) stored))
      (conj related_a related_b) in
  (* Existence: the graph relating each stored value to its unique image is
     admissible at the source shape, so the target container realises it. *)
  let shape = make_application (s.shape,value) in
  let image_of element target = make_exists (element,make_conjunction (source_at element,relates element target)) in
  let graph = make_abstractions ([position;y],image_of x y) in
  let graph_functional =
    let both = make_conjunction (image_of x y,image_of x' y') in
    let first,second = conjunct_pair (assumption both) in
    let pair = make_conjunction (source_at x,relates x y) and pair' = make_conjunction (source_at x',relates x' y') in
    let stored,related = conjunct_pair (assumption pair) and stored',related' = conjunct_pair (assumption pair') in
    let same = modus_ponens (specialise_list [position;x;x'] stored_unique) (conj stored stored') in
    let related' = equality_modus_ponens (apply_to_theorem (apply_to_term relation (sym same)) y') related' in
    let equal = choose x first (choose x' second (unique_image y y' stored related related')) in
    generalise_list [position;y;y'] (discharge both equal) in
  let graph_admissible = admissible_by t shape graph ~domain:[into;onto;images] ~functional:graph_functional in
  let realised = modus_ponens (specialise_list [shape;graph] generic_target_certificate.representation) graph_admissible in
  let w = make_variable ("w",t.value_type) in
  let lifted_at value = related_between s t relation value in
  let realises = make_conjunction (make_equation (make_application (t.shape,w),shape),
      make_equation (make_application (t.contents,w),graph)) in
  let realised_shape,realised_contents = conjunct_pair (assumption realises) in
  let stored_image = generalise_list [position;y] (fst (equality_implication_rule
      (beta_rule (apply_to_theorem (apply_to_theorem realised_contents position) y)))) in
  let points =
    let both = make_conjunction (source_at x,make_applications (t.contents,[w;position;y])) in
    let stored,image = conjunct_pair (assumption both) in
    let pair = make_conjunction (source_at x',relates x' y) in
    let stored',related = conjunct_pair (assumption pair) in
    let same = modus_ponens (specialise_list [position;x;x'] stored_unique) (conj stored stored') in
    let related = equality_modus_ponens (apply_to_theorem (apply_to_term relation (sym same)) y) related in
    generalise_list [position;x;y] (discharge both
      (choose x' (modus_ponens (specialise_list [position;y] stored_image) image) related)) in
  let lifted = Conversion_proof.by_normal (lifted_at value w) (conj (sym realised_shape) points) in
  let existence = choose w (existence realised) (exists (make_exists (w,lifted_at value w)) w lifted) in
  (* Uniqueness: two related values share the source shape, and each stored
     image is the unique image of the stored value at the same position. *)
  let left = make_variable ("left",t.value_type) and right = make_variable ("right",t.value_type) in
  let both = make_conjunction (lifted_at value left,lifted_at value right) in
  let left_related,right_related = conjunct_pair (assumption both) in
  let shapes_equal = transitivity (sym (left_conjunct left_related)) (left_conjunct right_related) in
  (* Values stored at the same position of two related values are images of
     the one source value the shared shape stores there. *)
  let same first first_related second_related position a b first_stored second_stored =
    let first_into,_,_ = admissibility_rules generic_target_certificate first in
    let enabled = modus_ponens (specialise position (enabled_transfer s (sym (left_conjunct first_related))))
        (modus_ponens (specialise position first_into) (simple_exists a first_stored)) in
    choose x (modus_ponens (specialise position onto) enabled) (
      let stored = assumption (source_at x) in
      let related other related_proof stored_proof = modus_ponens
          (specialise_list [position;x;other] (right_conjunct related_proof)) (conj stored stored_proof) in
      unique_image a b stored (related a first_related first_stored) (related b second_related second_stored)) in
  let forward = included generic_target_certificate left right ~shapes:shapes_equal ~same:(same left left_related right_related)
  and backward = included generic_target_certificate right left ~shapes:(sym shapes_equal) ~same:(same right right_related left_related) in
  let contents_equal = Container_graph.extensionality position y (implication_antisymmetry_rule
      (specialise_list [position;y] forward) (specialise_list [position;y] backward)) in
  let equal = modus_ponens (specialise_list [left;right] (separating generic_target_certificate))
      (conj shapes_equal contents_equal) in
  let uniqueness = generalise_list [left;right] (discharge both equal) in
  generic_law (generalise_list [relation;value] (discharge functional (uexists_intro existence uniqueness))))

let fresh_element ?(avoid=[]) ?(name="β") container =
  let c = container.presentation in
  let used = List.map destruct_type_variable (avoid @ type_variables c.value_type @ type_variables c.shape_type
      @ type_variables c.position_type @ [c.parameter] @ List.concat_map term_type_variables [c.shape;c.contents;c.enabled]) in
  let rec fresh name = if List.mem name used then fresh (name ^ "'") else make_type_variable name in
  fresh name

let relate_unique container =
  instantiate_law container ~target:(fresh_element container) (Deferred.force relate_unique_law)

let related_equality_law = Deferred.defer (fun () ->
  let s = generic in
  let left = make_variable ("left",s.value_type) and right = make_variable ("right",s.value_type) in
  let a = make_variable ("a",s.parameter) and b = make_variable ("b",s.parameter) in
  let equality = make_abstractions ([a;b],make_equation (a,b)) in
  let lifted = related_between s s equality left right in
  let lifted_proof = assumption lifted in
  (* Related values share their shape, and a value stored in either is the
     unique value stored in the other at the same enabled position. *)
  let shapes = left_conjunct lifted_proof and points = beta_rule (right_conjunct lifted_proof) in
  let same position a b first_stored second_stored =
    modus_ponens (specialise_list [position;a;b] points) (conj first_stored second_stored) in
  let reversed position a b first_stored second_stored = sym (same position b a second_stored first_stored) in
  let forward = included generic_certificate left right ~shapes ~same
  and backward = included generic_certificate right left ~shapes:(sym shapes) ~same:reversed in
  let position = make_variable ("position",s.position_type) and x = make_variable ("x",s.parameter) in
  let contents_equal = Container_graph.extensionality position x (implication_antisymmetry_rule
      (specialise_list [position;x] forward) (specialise_list [position;x] backward)) in
  let equal = modus_ponens (specialise_list [left;right] (separating generic_certificate))
      (conj shapes contents_equal) in
  let same = make_equation (left,right) in
  let _,_,functional = admissibility_rules generic_certificate left in
  let self_related = conj (reflexive (make_application (s.shape,left))) functional in
  let transport = beta_rule (apply_to_term (make_abstraction (right,lifted)) (assumption same)) in
  let reflexive = Conversion_proof.by_normal lifted (equality_modus_ponens transport (Conversion_proof.by_normal (left_side (conclusion transport)) self_related)) in
  generic_law (generalise_list [left;right]
    (implication_antisymmetry_rule (discharge lifted equal) (discharge same reflexive))))

let related_equality container =
  instantiate_law container ~target:container.presentation.parameter (Deferred.force related_equality_law)

let every_member_law = Deferred.defer (fun () ->
  let s = generic in
  let predicate = make_variable ("P",make_function_type (s.parameter,prop_type))
  and value = make_variable ("value",s.value_type) and x = make_variable ("x",s.parameter) in
  generic_law (Container_proof.derive_law [] (make_iterated_forall ([predicate;value],make_equation (
    every s predicate value,make_forall (x,make_implication (member s x value,make_application (predicate,x))))))))

let every_member container =
  instantiate_law container ~target:container.presentation.parameter (Deferred.force every_member_law)

(* A relation between the element types of [s] and [t]. *)
let relation_between (s : presentation) (t : presentation) name =
  make_variable (name,make_function_type (s.parameter,make_function_type (t.parameter,prop_type)))

(* The position and the two stored values a lifted relation quantifies,
   and its premise that both are stored there, of the expected statement. *)
let pointwise lifted =
  let variables,body = strip_forall (snd (destruct_conjunction lifted)) in
  match variables with
  | [position;x;y] -> position,x,y,fst (destruct_implication body)
  | _ -> Internal_error.violated "a lifted relation quantifies a position and two values"

(* [related_between target source (λy x. R x y) right left] from the
   assumption [related_between source target R left right]. *)
let converse_of (source : presentation) (target : presentation) relation left right =
  let shapes,points = conjunct_pair (assumption (related_between source target relation left right)) in
  let x = make_variable ("x",source.parameter) and y = make_variable ("y",target.parameter) in
  let flipped = make_abstractions ([y;x],make_applications (relation,[x;y])) in
  let expected = related_between target source flipped right left in
  let position,y,x,premise = pointwise expected in
  let target_stored,source_stored = conjunct_pair (assumption premise) in
  let related = modus_ponens (specialise_list [position;x;y] points) (conj source_stored target_stored) in
  Conversion_proof.by_normal expected (conj (sym shapes) (generalise_list [position;y;x] (discharge premise related)))

let related_converse_law = Deferred.defer (fun () ->
  let s = generic and t = generic_target in
  let relation = relation_between s t "R" in
  let left = make_variable ("left",s.value_type) and right = make_variable ("right",t.value_type) in
  let x = make_variable ("x",s.parameter) and y = make_variable ("y",t.parameter) in
  let flipped = make_abstractions ([y;x],make_applications (relation,[x;y])) in
  let forward = converse_of s t relation left right in
  let backward = Conversion_proof.by_normal (related_between s t relation left right) (converse_of t s flipped right left) in
  generic_law (generalise_list [relation;left;right] (implication_antisymmetry_rule
    (discharge (related_between t s flipped right left) backward)
    (discharge (related_between s t relation left right) forward))))

(* [member c element value] from the value stored at [position]. *)
let member_at (c : presentation) value position element stored =
  exists (member c element value) position stored

(* A position at which [value] stores [x] is one at which [other], of the
   same shape, stores some value. *)
let enabled_at (s : presentation) certificate other_certificate value other shapes position x stored =
  let into,_,_ = admissibility_rules certificate value and _,onto,_ = admissibility_rules other_certificate other in
  modus_ponens (specialise position onto) (modus_ponens (specialise position (enabled_transfer s shapes))
    (modus_ponens (specialise position into) (simple_exists x stored)))

let related_member_law = Deferred.defer (fun () ->
  let s = generic and t = generic_target in
  let relation = relation_between s t "R" in
  let left = make_variable ("left",s.value_type) and right = make_variable ("right",t.value_type) in
  let position = make_variable ("position",s.position_type) in
  let x = make_variable ("x",s.parameter) and y = make_variable ("y",t.parameter) in
  let lifted = related_between s t relation left right in
  let shapes,points = conjunct_pair (assumption lifted) in
  let stored = assumption (make_applications (s.contents,[left;position;x])) in
  let image = assumption (make_applications (t.contents,[right;position;y])) in
  let found = make_exists (y,make_conjunction (member t y right,make_applications (relation,[x;y]))) in
  let witness = conj (member_at t right position y image)
      (modus_ponens (specialise_list [position;x;y] points) (conj stored image)) in
  let found_at = choose y (enabled_at s generic_certificate generic_target_certificate left right shapes position x stored)
      (exists found y witness) in
  generic_law (generalise_list [relation;left;right;x]
    (discharge lifted (discharge (member s x left) (choose position (assumption (member s x left)) found_at)))))

let related_mono_member_law = Deferred.defer (fun () ->
  let s = generic and t = generic_target in
  let relation = relation_between s t "R" and stronger = relation_between s t "S" in
  let left = make_variable ("left",s.value_type) and right = make_variable ("right",t.value_type) in
  let x = make_variable ("x",s.parameter) and y = make_variable ("y",t.parameter) in
  let strengthening = make_iterated_forall ([x;y],make_implication (member s x left,make_implication (member t y right,
      make_implication (make_applications (relation,[x;y]),make_applications (stronger,[x;y]))))) in
  let lifted = related_between s t relation left right in
  let shapes,points = conjunct_pair (assumption lifted) in
  let position,x,y,premise = pointwise (related_between s t stronger left right) in
  let source_stored,target_stored = conjunct_pair (assumption premise) in
  let related = modus_ponens (specialise_list [position;x;y] points) (assumption premise) in
  let strengthened = modus_ponens (modus_ponens (modus_ponens (specialise_list [x;y] (assumption strengthening))
                                                   (member_at s left position x source_stored))
                                     (member_at t right position y target_stored)) related in
  generic_law (generalise_list [relation;stronger;left;right] (discharge strengthening (discharge lifted
    (conj shapes (generalise_list [position;x;y] (discharge premise strengthened)))))))

let related_compose_law = Deferred.defer (fun () ->
  let s = generic and t = generic_target and u = generic_final in
  let first = relation_between s t "R" and second = relation_between t u "S" in
  let left = make_variable ("left",s.value_type) and middle = make_variable ("middle",t.value_type)
  and right = make_variable ("right",u.value_type) in
  let x = make_variable ("x",s.parameter) and y = make_variable ("y",t.parameter) and z = make_variable ("z",u.parameter) in
  let composite = make_abstractions ([x;z],make_exists (y,make_conjunction (make_applications (first,[x;y]),
      make_applications (second,[y;z])))) in
  let first_lifted = related_between s t first left middle and second_lifted = related_between t u second middle right in
  let first_shapes,first_points = conjunct_pair (assumption first_lifted)
  and second_points = snd (conjunct_pair (assumption second_lifted)) in
  let second_shapes = fst (conjunct_pair (assumption second_lifted)) in
  let expected = related_between s u composite left right in
  let position,x,z,premise = pointwise expected in
  let source_stored,final_stored = conjunct_pair (assumption premise) in
  let between = assumption (make_applications (t.contents,[middle;position;y])) in
  let through = make_exists (y,make_conjunction (make_applications (first,[x;y]),make_applications (second,[y;z]))) in
  let witness = conj (modus_ponens (specialise_list [position;x;y] first_points) (conj source_stored between))
      (modus_ponens (specialise_list [position;y;z] second_points) (conj between final_stored)) in
  let related = choose y (enabled_at s generic_certificate generic_target_certificate left middle first_shapes
                            position x source_stored) (exists through y witness) in
  let law = Conversion_proof.by_normal expected (conj (transitivity first_shapes second_shapes)
      (generalise_list [position;x;z] (discharge premise related))) in
  generalise_list [u.shape;u.contents] (generic_law (generalise_list [first;second;left;middle;right]
    (discharge first_lifted (discharge second_lifted law)))))

let element ?target container = match target with
  | Some target -> target
  | None -> fresh_element container

let related_converse ?target container =
  instantiate_law container ~target:(element ?target container) (Deferred.force related_converse_law)

let related_member ?target container =
  instantiate_law container ~target:(element ?target container) (Deferred.force related_member_law)

let related_mono_member ?target container =
  instantiate_law container ~target:(element ?target container) (Deferred.force related_mono_member_law)

let related_compose ?target ?final container =
  let target = element ?target container in
  let final = match final with
    | Some final -> final
    | None -> fresh_element ~avoid:[target] ~name:"γ" container in
  instantiate_generic container ~target ~final (Deferred.force related_compose_law)
