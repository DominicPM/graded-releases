[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

type prepared = {
  outer : Container.t;
  inner : Container.t;
  presentation : Container.presentation;
  obligations : Container.prepared;
  admissibility : thm;
  computation : thm;
  outer_mapping : Container_map.t;
}

let prepare ~tuple:(module Tuple : Tuple.S) signature ~outer ~mapping ~inner =
  let a = outer.Container.presentation and b = inner.Container.presentation in
  let source = Container.instantiate [b.value_type,to_type_variable a.parameter] outer
  and shapes = Container.instantiate [b.shape_type,to_type_variable a.parameter] outer in
  let c = source.presentation and s = shapes.presentation in
  let position_type = Tuple.product_type a.position_type b.position_type in
  let value = make_variable ("value",c.value_type) and shape = make_variable ("shape",s.value_type) in
  let position = make_variable ("position",position_type) and x = make_variable ("x",b.parameter) in
  let nested = make_variable ("nested",b.value_type) and nested_shape = make_variable ("nested_shape",b.shape_type) in
  let shape_map = instantiate [b.value_type,to_type_variable a.parameter;b.shape_type,to_type_variable mapping.Container_map.target_parameter]
      mapping.constant in
  let presentation = {
    Container.parameter=b.parameter;value_type=c.value_type;shape_type=s.value_type;position_type;
    shape=make_application (shape_map,b.shape);
    contents=make_abstractions ([value;position;x],make_exists (nested,make_conjunction (
      make_applications (c.contents,[value;Tuple.mk_fst position;nested]),
      make_applications (b.contents,[nested;Tuple.mk_snd position;x]))));
    enabled=make_abstractions ([shape;position],make_exists (nested_shape,make_conjunction (
      make_applications (s.contents,[shape;Tuple.mk_fst position;nested_shape]),
      make_applications (b.enabled,[nested_shape;Tuple.mk_snd position]))))} in
  let obligations = Container.prepare signature presentation in
  let goal,_ = Container.obligations obligations in
  let computation = instantiate_type_variables [b.value_type,to_type_variable a.parameter;b.shape_type,to_type_variable mapping.target_parameter] mapping.computation in
  let rules = [beta_rule computation] @ Tuple.rewrites in
  let normal = beta_normalise_conversion goal in
  let variables,body = strip_forall (right_side (conclusion normal)) in
  let value,position = match variables with [value;position] -> value,position | _ -> assert false in
  let outer_at = beta_rule (specialise (Tuple.mk_fst position) (specialise value source.admissibility)) in
  let inner_at = beta_rule (specialise (Tuple.mk_snd position) (specialise nested inner.admissibility)) in
  let inner_domain = generalise nested (left_conjunct inner_at)
  and inner_functional = generalise nested (right_conjunct inner_at) in
  let facts = [right_conjunct outer_at;inner_domain;inner_functional] in
  let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem))
      (term_support goal) (rules @ facts) in
  let domain_goal,functional_goal = destruct_conjunction body in
  (* Transport the graph equation through the enabled observation before beta
     reduction. Lambda-defined graphs otherwise lose the head to which the
     map computation rule applies. *)
  let mapped_contents = right_conjunct (specialise_list [b.shape;value] computation) in
  let graph = variant (free_variables body) (make_variable ("mapped_graph",type_of (left_side (conclusion mapped_contents)))) in
  let observation = make_abstraction (graph,make_exists (nested_shape,make_conjunction (
      make_applications (graph,[Tuple.mk_fst position;nested_shape]),
      make_applications (b.enabled,[nested_shape;Tuple.mk_snd position])))) in
  let mapped_domain = beta_rule (apply_to_term observation mapped_contents) in
  let domain_goal' = make_equation (left_side domain_goal,right_side (conclusion mapped_domain)) in
  (* Exchange the child and inner-value witnesses through the certified
     inner domain law, without searching inside a composite content graph. *)
  let available,enabled = destruct_equation domain_goal' in
  let child,nested_exists = destruct_exists available in
  let selected,properties = destruct_exists nested_exists in
  let outer_member,inner_member = conjunct_pair (assumption properties) in
  let inner_domain_at = specialise selected inner_domain in
  let inner_available = left_side (conclusion inner_domain_at) in
  let inner_enabled = equality_modus_ponens inner_domain_at (exists inner_available child inner_member) in
  let shape_witness = right_side (conclusion (beta_normalise_conversion (make_application (b.shape,selected)))) in
  let shape_variable,shape_properties = destruct_exists enabled in
  let shape_properties = substitute [shape_witness,to_variable shape_variable] shape_properties in
  let mapped_exists,_ = destruct_conjunction shape_properties in
  let mapped = exists mapped_exists selected (conj outer_member (reflexive shape_witness)) in
  let forward = exists enabled shape_witness (conj mapped inner_enabled) in
  let forward = choose selected (assumption nested_exists) forward in
  let forward = discharge available (choose child (assumption available) forward) in
  let shape_variable,shape_properties = destruct_exists enabled in
  let mapped,active = conjunct_pair (assumption shape_properties) in
  let selected,properties = destruct_exists (conclusion mapped) in
  let outer_member,shape_equal = conjunct_pair (assumption properties) in
  let active_function = make_abstraction (shape_variable,make_applications (b.enabled,[shape_variable;Tuple.mk_snd position])) in
  let inner_enabled = equality_modus_ponens (beta_rule (apply_to_term active_function shape_equal)) active in
  let inner_domain_at = specialise selected inner_domain in
  let inner_exists = equality_modus_ponens (sym inner_domain_at) inner_enabled in
  let witness,inner_member = destruct_exists (conclusion inner_exists) in
  let nested_goal = substitute [witness,to_variable child] nested_exists in
  let realised = exists nested_goal selected (conj outer_member (assumption inner_member)) in
  let realised = exists available witness realised in
  let realised = choose witness inner_exists realised in
  let realised = choose selected mapped realised in
  let backward = discharge enabled (choose shape_variable (assumption enabled) realised) in
  let domain = transitivity (implication_antisymmetry_rule forward backward) (sym mapped_domain) in
  let functional = Tactics.prove ~bound functional_goal Tactics.(
    rewrite_tac rules >> Iprover.iprover ~depth:4 [right_conjunct outer_at;inner_functional]) in
  let admissibility = equality_modus_ponens (sym normal) (generalise_list variables (conj domain functional)) in
  {outer;inner;presentation;obligations;admissibility;computation;outer_mapping=mapping}

let mapping_arguments prepared (mapping : Container_map.t) =
  let a = prepared.outer.Container.presentation and b = prepared.inner.Container.presentation in
  let outer_mapping = prepared.outer_mapping in
  let used = type_variables a.value_type @ type_variables b.value_type @ type_variables (type_of mapping.constant)
      @ type_variables (type_of outer_mapping.constant) in
  let rec fresh name =
    if List.exists (type_equal (make_type_variable name)) used then fresh (name ^ "'") else make_type_variable name in
  let target = fresh "mapped" in
  let f = make_variable ("f",make_function_type (b.parameter,target)) in
  let value = make_variable ("value",prepared.presentation.value_type) in
  let inner_substitution = [target,to_type_variable mapping.target_parameter] in
  let inner_map = make_application (instantiate inner_substitution mapping.constant,f) in
  target,f,value,inner_map

let mapping_shape prepared ~inner:(mapping : Container_map.t) =
  let a = prepared.outer.Container.presentation and b = prepared.inner.Container.presentation in
  let outer_mapping = prepared.outer_mapping in
  let target,f,value,inner_map = mapping_arguments prepared mapping in
  let target_inner = Container.instantiate [target,to_type_variable b.parameter] prepared.inner in
  let child = make_variable ("child",b.value_type) in
  let composition = Container_map.composition_law prepared.outer outer_mapping in
  let variables,_ = strip_forall (conclusion composition) in
  let source,intermediate = destruct_function_type (type_of (Internal_error.nth variables 0))
  and _,result = destruct_function_type (type_of (Internal_error.nth variables 1)) in
  let composition = instantiate_type_variables [b.value_type,to_type_variable source;target_inner.presentation.value_type,to_type_variable intermediate;
      b.shape_type,to_type_variable result] composition in
  let composition = specialise_list [inner_map;target_inner.presentation.shape;value] composition in
  let inner_shape = left_conjunct (specialise_list [f;child]
      (instantiate_type_variables [target,to_type_variable mapping.target_parameter] mapping.computation)) in
  let normalize = Conversion_proof.beta_eta in
  let functions = conversion_rule normalize (abstraction_congruence child inner_shape) in
  let shape_mapping = instantiate [b.value_type,to_type_variable a.parameter;b.shape_type,to_type_variable outer_mapping.target_parameter]
      outer_mapping.constant in
  let equal = apply_to_theorem (apply_to_term shape_mapping functions) value in
  generalise_list [f;value] (transitivity (conversion_rule normalize composition) (conversion_rule normalize equal))

let mapping_contents ~tuple:(module Tuple : Tuple.S) prepared ~inner:(mapping : Container_map.t) =
  let a = prepared.outer.Container.presentation and b = prepared.inner.Container.presentation in
  let target,f,value,inner_map = mapping_arguments prepared mapping in
  let target_inner = Container.instantiate [target,to_type_variable b.parameter] prepared.inner in
  let source_outer = Container.instantiate [b.value_type,to_type_variable a.parameter] prepared.outer in
  let outer_substitution = [b.value_type,to_type_variable a.parameter;
      target_inner.presentation.value_type,to_type_variable prepared.outer_mapping.target_parameter] in
  let outer_map = instantiate outer_substitution prepared.outer_mapping.constant in
  let mapped = make_applications (outer_map,[inner_map;value]) in
  let outer_law = right_conjunct (specialise_list [inner_map;value]
      (instantiate_type_variables outer_substitution prepared.outer_mapping.computation)) in
  let source_graph = make_application (source_outer.presentation.contents,value) in
  let graph = make_variable ("graph",type_of (left_side (conclusion outer_law))) in
  let substitute = make_abstraction (graph,Container_graph.bind graph target_inner.presentation.contents) in
  let normalize = Conversion_proof.beta_eta in
  let outer_law = conversion_rule normalize (apply_to_term substitute outer_law) in
  let outer_transport = Container_graph.transport_outer inner_map source_graph target_inner.presentation.contents in
  let outer_transport = transitivity outer_law (conversion_rule normalize outer_transport) in
  let child = make_variable ("child",b.value_type) in
  let inner_law = right_conjunct (specialise_list [f;child]
      (instantiate_type_variables [target,to_type_variable mapping.target_parameter] mapping.computation)) in
  let families = abstraction_congruence child inner_law in
  let family = make_variable ("family",type_of (left_side (conclusion families))) in
  let substitute = make_abstraction (family,Container_graph.bind source_graph family) in
  let inner_law = conversion_rule normalize (apply_to_term substitute families) in
  let inner_transport = conversion_rule normalize
      (Container_graph.transport_inner f source_graph b.contents) in
  let curried = transitivity outer_transport (transitivity inner_law inner_transport) in
  let function_value = make_variable ("curried",type_of (left_side (conclusion curried))) in
  let position = make_variable ("position",prepared.presentation.position_type)
  and element = make_variable ("element",target) in
  let uncurry = make_abstraction (function_value,make_abstractions ([position;element],
      make_applications (function_value,[Tuple.mk_fst position;Tuple.mk_snd position;element]))) in
  let contents = conversion_rule normalize (apply_to_term uncurry curried) in
  let expected = make_equation (make_application (instantiate [target,to_type_variable b.parameter] prepared.presentation.contents,mapped),
      Container_graph.transport f (make_application (prepared.presentation.contents,value))) in
  let contents = equality_modus_ponens (sym (normalize expected)) contents in
  generalise_list [f;value] contents

let mapping_equation ~tuple prepared ~container ~mapping:(mapping : Container_map.t)
    ~inner:(inner_mapping : Container_map.t) =
  let a = prepared.outer.Container.presentation and b = prepared.inner.Container.presentation in
  let target,f,value,inner_map = mapping_arguments prepared inner_mapping in
  let target_inner = substitute_types [target,to_type_variable b.parameter] b.value_type in
  let outer = prepared.outer_mapping in
  let candidate = make_applications (instantiate [b.value_type,to_type_variable a.parameter;target_inner,to_type_variable outer.target_parameter]
      outer.constant,[inner_map;value]) in
  let mapped = make_applications (instantiate [target,to_type_variable mapping.target_parameter] mapping.constant,[f;value]) in
  let computation = specialise_list [f;value] (instantiate_type_variables [target,to_type_variable mapping.target_parameter] mapping.computation) in
  let normalize = Conversion_proof.beta_eta in
  let shape = transitivity (conversion_rule normalize (left_conjunct computation))
      (sym (conversion_rule normalize (specialise_list [f;value] (mapping_shape prepared ~inner:inner_mapping)))) in
  let contents = transitivity (conversion_rule normalize (right_conjunct computation))
      (sym (conversion_rule normalize (specialise_list [f;value] (mapping_contents ~tuple prepared ~inner:inner_mapping)))) in
  let target_container = Container.instantiate [target,to_type_variable b.parameter] container in
  let separated = specialise_list [mapped;candidate] (Container.separating target_container) in
  let premise,_ = destruct_implication (conclusion separated) in
  let properties = conj shape contents in
  let properties = equality_modus_ponens (sym (normalize premise)) (conversion_rule normalize properties) in
  generalise_list [f;value] (modus_ponens separated properties)

let member_equation ~tuple:(module Tuple : Tuple.S) prepared =
  let a = prepared.outer.Container.presentation and b = prepared.inner.Container.presentation in
  let c = (Container.instantiate [b.value_type,to_type_variable a.parameter] prepared.outer).presentation in
  let p = prepared.presentation in
  let y = make_variable ("y",b.parameter) and value = make_variable ("value",p.value_type) in
  let nested = make_variable ("nested",b.value_type) and position = make_variable ("position",p.position_type) in
  let outer_member = Container.member c nested value and inner_member = Container.member b y nested in
  let fibre = make_conjunction (outer_member,inner_member) in
  let fibres = make_exists (nested,fibre) in
  let stored outer_position inner_position = make_conjunction (
      make_applications (c.contents,[value;outer_position;nested]),make_applications (b.contents,[nested;inner_position;y])) in
  let through position = make_exists (nested,stored (Tuple.mk_fst position) (Tuple.mk_snd position)) in
  let whole = make_exists (position,through position) in
  let instance membership witness =
    let bound,body = destruct_exists membership in substitute [witness,to_variable bound] body in
  (* A composite position pairs an outer position storing the nested value
     with an inner position of that value storing the element. *)
  let pair = stored (Tuple.mk_fst position) (Tuple.mk_snd position) in
  let outer_stored,inner_stored = conjunct_pair (assumption pair) in
  let found = exists fibres nested (conj (exists outer_member (Tuple.mk_fst position) outer_stored)
      (exists inner_member (Tuple.mk_snd position) inner_stored)) in
  let forward = choose position (assumption whole) (choose nested (assumption (through position)) found) in
  let outer_position = make_variable ("outer_position",c.position_type)
  and inner_position = make_variable ("inner_position",b.position_type) in
  let outer_at = instance outer_member outer_position and inner_at = instance inner_member inner_position in
  let paired = Tuple.mk_pair outer_position inner_position in
  let first = Tuple.projection_conversion (Tuple.mk_fst paired) and second = Tuple.projection_conversion (Tuple.mk_snd paired) in
  let outer_moved = application_congruence (apply_to_term (make_application (c.contents,value)) first) (reflexive nested)
  and inner_moved = application_congruence (apply_to_term (make_application (b.contents,nested)) second) (reflexive y) in
  let moved = conj (equality_modus_ponens (sym outer_moved) (assumption outer_at))
      (equality_modus_ponens (sym inner_moved) (assumption inner_at)) in
  let found = exists whole paired (exists (through paired) nested moved) in
  let outer_present,inner_present = conjunct_pair (assumption fibre) in
  let backward = choose nested (assumption fibres)
      (choose outer_position outer_present (choose inner_position inner_present found)) in
  let equivalence = implication_antisymmetry_rule (discharge whole forward) (discharge fibres backward) in
  generalise_list [y;value] (Conversion_proof.by_normal (make_equation (Container.member p y value,fibres)) equivalence)

let relation_preserves ~tuple:(module Tuple : Tuple.S) ?target prepared =
  let a = prepared.outer.Container.presentation and b = prepared.inner.Container.presentation in
  let target = Option.value ~default:b.parameter target in
  let at_target = [target,to_type_variable b.parameter] in
  let bt = (Container.instantiate at_target prepared.inner).presentation in
  let outer = Container.instantiate [b.value_type,to_type_variable a.parameter] prepared.outer
  and outer_target = Container.instantiate [bt.value_type,to_type_variable a.parameter] prepared.outer
  and shapes = Container.instantiate [b.shape_type,to_type_variable a.parameter] prepared.outer in
  let relation = make_variable ("R",make_function_type (b.parameter,make_function_type (target,prop_type))) in
  let left = make_variable ("left",prepared.presentation.value_type)
  and right = make_variable ("right",substitute_types at_target prepared.presentation.value_type) in
  let u = make_variable ("u",b.value_type) and v = make_variable ("v",bt.value_type) in
  let inner_related = make_abstractions ([u;v],Container.related b relation u v) in
  let nested = Container.related_between outer.presentation outer_target.presentation inner_related left right in
  let source_shape,source_points = conjunct_pair (assumption nested) in
  let normalize = Conversion_proof.beta_eta in
  let by_normal = Conversion_proof.by_conversion normalize in
  let p = make_variable ("outer_position",a.position_type) in
  let left_graph = make_application (outer.presentation.contents,left)
  and right_graph = make_application (outer_target.presentation.contents,right) in
  let left_domain = left_conjunct (specialise_list [left;p] outer.admissibility)
  and right_domain = left_conjunct (specialise_list [right;p] outer_target.admissibility) in
  let shape = make_variable ("outer_shape",outer.presentation.shape_type) in
  let at_enabled = make_abstraction (shape,make_applications (outer.presentation.enabled,[shape;p])) in
  let enabled_equal = beta_rule (apply_to_term at_enabled source_shape) in
  let domains = generalise p (transitivity (conversion_rule normalize left_domain)
      (transitivity (conversion_rule normalize enabled_equal) (sym (conversion_rule normalize right_domain)))) in
  let matching = make_conjunction (make_applications (left_graph,[p;u]),make_applications (right_graph,[p;v])) in
  let related = beta_rule (modus_ponens (specialise_list [p;u;v] source_points) (assumption matching)) in
  let matching_shapes = generalise_list [p;u;v] (discharge matching (left_conjunct related)) in
  let transported = Container_graph.congruent_transport b.shape left_graph bt.shape right_graph in
  let domain_goal,rest = destruct_implication (conclusion transported) in
  let shape_goal,_ = destruct_implication rest in
  let transported = modus_ponens (modus_ponens transported (by_normal domain_goal domains)) (by_normal shape_goal matching_shapes) in
  let mapping = prepared.outer_mapping in
  let substitution = [b.value_type,to_type_variable a.parameter;b.shape_type,to_type_variable mapping.target_parameter] in
  let substitution_target = [bt.value_type,to_type_variable a.parameter;b.shape_type,to_type_variable mapping.target_parameter] in
  let map = make_application (instantiate substitution mapping.constant,b.shape)
  and map_target = make_application (instantiate substitution_target mapping.constant,bt.shape) in
  let left_law = specialise_list [b.shape;left] (instantiate_type_variables substitution mapping.computation)
  and right_law = specialise_list [bt.shape;right] (instantiate_type_variables substitution_target mapping.computation) in
  let shape = transitivity (conversion_rule normalize (left_conjunct left_law))
      (transitivity (conversion_rule normalize source_shape) (sym (conversion_rule normalize (left_conjunct right_law)))) in
  let contents = transitivity (conversion_rule normalize (right_conjunct left_law))
      (transitivity (conversion_rule normalize transported) (sym (conversion_rule normalize (right_conjunct right_law)))) in
  let separated = specialise_list [make_application (map,left);make_application (map_target,right)] (Container.separating shapes) in
  let premise,_ = destruct_implication (conclusion separated) in
  let equal_shapes = modus_ponens separated (by_normal premise (conj shape contents)) in
  let lifted = Container.related prepared.presentation relation left right in
  let expected_shape,expected_points = destruct_conjunction lifted in
  let variables,body = strip_forall expected_points in
  let position,x,y = match variables with [position;x;y] -> position,x,y | _ -> assert false in
  let premise,_ = destruct_implication body in
  let observed_left,observed_right = conjunct_pair (assumption premise) in
  let observed_left = conversion_rule normalize observed_left and observed_right = conversion_rule normalize observed_right in
  let left_value,left_properties = destruct_exists (conclusion observed_left) in
  let original,right_properties = destruct_exists (conclusion observed_right) in
  let right_value = variant (left_value :: free_variables premise) original in
  let right_properties = substitute [right_value,to_variable original] right_properties in
  let left_outer,left_inner = conjunct_pair (assumption left_properties)
  and right_outer,right_inner = conjunct_pair (assumption right_properties) in
  let same_position = specialise_list [Tuple.mk_fst position;left_value;right_value] source_points in
  let expected,_ = destruct_implication (conclusion same_position) in
  let inner_relation = beta_rule (modus_ponens same_position (by_normal expected (conj left_outer right_outer))) in
  let inner_points = specialise_list [Tuple.mk_snd position;x;y] (right_conjunct inner_relation) in
  let expected,_ = destruct_implication (conclusion inner_points) in
  let related = modus_ponens inner_points (by_normal expected (conj left_inner right_inner)) in
  let related = choose right_value observed_right related in
  let related = choose left_value observed_left related in
  let points = generalise_list variables (discharge premise related) in
  generalise_list [relation;left;right] (discharge nested (conj (by_normal expected_shape equal_shapes) points))

(* The converse of [relation_preserves]. Composite values related at their
   live elements have equal shape maps, so equal outer shapes by the map's
   computation law; at an outer position, the inner values stored there
   have their shapes stored in the equal shape maps, so equal shapes by
   functionality; and their contents at matching inner positions are
   composite contents, so related. *)
let relation_reflects ~tuple:(module Tuple : Tuple.S) ?target prepared =
  let a = prepared.outer.Container.presentation and b = prepared.inner.Container.presentation in
  let target = Option.value ~default:b.parameter target in
  let at_target = [target,to_type_variable b.parameter] in
  let bt = (Container.instantiate at_target prepared.inner).presentation in
  let outer = Container.instantiate [b.value_type,to_type_variable a.parameter] prepared.outer
  and outer_target = Container.instantiate [bt.value_type,to_type_variable a.parameter] prepared.outer
  and shapes = Container.instantiate [b.shape_type,to_type_variable a.parameter] prepared.outer in
  let relation = make_variable ("R",make_function_type (b.parameter,make_function_type (target,prop_type))) in
  let left = make_variable ("left",prepared.presentation.value_type)
  and right = make_variable ("right",substitute_types at_target prepared.presentation.value_type) in
  let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.pure_rewrite_conversion
      [Tuple.Product.fst_pair;Tuple.Product.snd_pair]) Matching.eta_conversion) in
  let by_normal = Conversion_proof.by_conversion normalize in
  (* [⊢ statement] from [⊢ member ∧ inner] for a statement normalising to
     [∃w. member' ∧ inner'] at the witness [w := value]. *)
  let witnessed statement value member inner =
    let normal = right_side (conclusion (normalize statement)) in
    let witness,body = destruct_exists normal in
    let instance = substitute [value,to_variable witness] body in
    by_normal statement (exists normal value (by_normal instance (conj member inner))) in
  let stored_child theorem = snd (destruct_application (conclusion theorem)) in
  let composite = Container.related prepared.presentation relation left right in
  let composite_shape,composite_points = conjunct_pair (assumption composite) in
  let mapping = prepared.outer_mapping in
  let substitution = [b.value_type,to_type_variable a.parameter;b.shape_type,to_type_variable mapping.target_parameter] in
  let substitution_target = [bt.value_type,to_type_variable a.parameter;b.shape_type,to_type_variable mapping.target_parameter] in
  let mapped_left = make_application (make_application (instantiate substitution mapping.constant,b.shape),left)
  and mapped_right = make_application (make_application (instantiate substitution_target mapping.constant,bt.shape),right) in
  let left_law = specialise_list [b.shape;left] (instantiate_type_variables substitution mapping.computation)
  and right_law = specialise_list [bt.shape;right] (instantiate_type_variables substitution_target mapping.computation) in
  let maps_equal = by_normal (make_equation (mapped_left,mapped_right)) composite_shape in
  let outer_shape =
    let mapped = conversion_rule normalize (apply_to_term shapes.presentation.shape maps_equal) in
    transitivity (sym (conversion_rule normalize (left_conjunct left_law)))
      (transitivity mapped (conversion_rule normalize (left_conjunct right_law))) in
  let outer_shape = by_normal (make_equation (make_application (outer.presentation.shape,left),
                                              make_application (outer_target.presentation.shape,right))) outer_shape in
  let p = make_variable ("outer_position",a.position_type) in
  let u = make_variable ("u",b.value_type) and v = make_variable ("v",bt.value_type) in
  let matching = make_conjunction (make_applications (outer.presentation.contents,[left;p;u]),
                                   make_applications (outer_target.presentation.contents,[right;p;v])) in
  let left_member,right_member = conjunct_pair (assumption matching) in
  (* [⊢ contents (map shape value) p (shape child)] for a child stored at [p]. *)
  let shape_stored law mapped child_shape member =
    let at = apply_to_theorem (apply_to_theorem (right_conjunct law) p) child_shape in
    let statement = make_applications (shapes.presentation.contents,[mapped;p;child_shape]) in
    let transported = witnessed (right_side (conclusion at)) (stored_child member) member (reflexive child_shape) in
    by_normal statement (equality_modus_ponens (sym at) transported) in
  let shape_u = make_application (b.shape,u) and shape_v = make_application (bt.shape,v) in
  let left_shape = shape_stored left_law mapped_left shape_u left_member
  and right_shape = shape_stored right_law mapped_right shape_v right_member in
  let moved =
    let m = variant (free_variables mapped_left @ free_variables mapped_right @ [p;u;v])
        (make_variable ("mapped",type_of mapped_left)) in
    let moving = apply_to_term (make_abstraction (m,make_applications (shapes.presentation.contents,[m;p;shape_u]))) maps_equal in
    equality_modus_ponens (conversion_rule normalize moving) (conversion_rule normalize left_shape) in
  let functional = right_conjunct (conversion_rule normalize (specialise_list [mapped_right;p] shapes.admissibility)) in
  let functional = specialise_list [shape_u;shape_v] functional in
  let premise,_ = destruct_implication (conclusion functional) in
  let inner_shape = modus_ponens functional (by_normal premise (conj moved right_shape)) in
  let q = make_variable ("inner_position",b.position_type) in
  let x = make_variable ("x",b.parameter) and y = make_variable ("y",target) in
  let below = make_conjunction (make_applications (b.contents,[u;q;x]),make_applications (bt.contents,[v;q;y])) in
  let below_left,below_right = conjunct_pair (assumption below) in
  let at_composite = specialise_list [Tuple.mk_pair p q;x;y] composite_points in
  let premise,_ = destruct_implication (conclusion at_composite) in
  let stored_left,stored_right = destruct_conjunction premise in
  let related = modus_ponens at_composite (conj (witnessed stored_left u left_member below_left)
                                               (witnessed stored_right v right_member below_right)) in
  let inner_points = generalise_list [q;x;y] (discharge below related) in
  let inner_related = by_normal (Container.related b relation u v) (conj inner_shape inner_points) in
  let points = generalise_list [p;u;v] (discharge matching inner_related) in
  let w = make_variable ("w",bt.value_type) in
  let nested_relation = make_abstractions ([u;w],Container.related b relation u w) in
  let nested = Container.related_between outer.presentation outer_target.presentation nested_relation left right in
  generalise_list [relation;left;right] (discharge composite (by_normal nested (conj outer_shape points)))

let fibre_realisation ~tuple:(module Tuple : Tuple.S) prepared =
  let a = prepared.outer.Container.presentation and b = prepared.inner.Container.presentation in
  let shapes = Container.instantiate [b.shape_type,to_type_variable a.parameter] prepared.outer in
  let c = prepared.presentation in
  let shape = make_variable ("shape",c.shape_type) in
  let graph = make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type))) in
  let position = make_variable ("outer_position",a.position_type) in
  let inner_shape = make_variable ("inner_shape",b.shape_type) in
  let inner_position = make_variable ("inner_position",b.position_type) and x = make_variable ("x",c.parameter) in
  let graph_at = make_abstractions ([inner_position;x],make_applications (graph,[Tuple.mk_pair position inner_position;x])) in
  let condition = Container.admissible c shape graph in
  let member = make_applications (shapes.presentation.contents,[shape;position;inner_shape]) in
  let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.pure_rewrite_conversion
      [Tuple.Product.fst_pair;Tuple.Product.snd_pair;Tuple.Product.pair_eta]) Matching.eta_conversion) in
  let by_normal = Conversion_proof.by_conversion normalize in
  let inner_goal = Container.admissible b inner_shape graph_at in
  let inner_normal = normalize inner_goal in
  let q,body = destruct_forall (right_side (conclusion inner_normal)) in
  let domain_goal,functional_goal = destruct_conjunction body in
  let composite_at = conversion_rule normalize (specialise (Tuple.mk_pair position q) (assumption condition)) in
  let outer_at = conversion_rule normalize (specialise position (specialise shape shapes.admissibility)) in
  (* Restrict the composite domain to the selected outer fibre using the
     checked outer functionality certificate. Keep this transport explicit:
     normalising a function container turns membership into an equality. *)
  let composite_domain = left_conjunct composite_at in
  let available,enabled_fibre = destruct_equation (conclusion composite_domain) in
  let selected,properties = destruct_exists enabled_fibre in
  let selected_member,selected_enabled = conjunct_pair (assumption properties) in
  let member_proof = conversion_rule normalize (assumption member) in
  let same_shape = modus_ponens (specialise_list [selected;inner_shape] (right_conjunct outer_at))
      (conj selected_member member_proof) in
  let enabled = make_abstraction (selected,make_applications (b.enabled,[selected;q])) in
  let enabled_equal = conversion_rule normalize (apply_to_term enabled same_shape) in
  let forward = equality_modus_ponens enabled_equal selected_enabled in
  let forward = choose selected (equality_modus_ponens composite_domain (assumption available)) forward in
  let forward = discharge available forward in
  let _,enabled_inner = destruct_equation domain_goal in
  let backward = exists enabled_fibre inner_shape
      (conj member_proof (assumption enabled_inner)) in
  let backward = discharge enabled_inner (equality_modus_ponens (sym composite_domain) backward) in
  let domain = by_normal domain_goal (implication_antisymmetry_rule forward backward) in
  let functional = by_normal functional_goal (right_conjunct composite_at) in
  let admissible = equality_modus_ponens (sym inner_normal) (generalise q (conj domain functional)) in
  let unique = modus_ponens (specialise_list [inner_shape;graph_at] prepared.inner.representation) admissible in
  generalise_list [shape;graph;position;inner_shape] (discharge condition (discharge member unique))

let reconstructing_graph ~tuple:(module Tuple : Tuple.S) prepared shape graph =
  let a = prepared.outer.Container.presentation and b = prepared.inner.Container.presentation in
  let shapes = Container.instantiate [b.shape_type,to_type_variable a.parameter] prepared.outer in
  let position = make_variable ("outer_position",a.position_type) in
  let value = make_variable ("inner_value",b.value_type) and inner_shape = make_variable ("inner_shape",b.shape_type) in
  let q = make_variable ("inner_position",b.position_type) and x = make_variable ("x",b.parameter) in
  let graph_at = make_abstractions ([q;x],make_applications (graph,[Tuple.mk_pair position q;x])) in
  make_abstractions ([position;value],make_exists (inner_shape,make_conjunctions [
    make_applications (shapes.presentation.contents,[shape;position;inner_shape]);
    make_equation (make_application (b.shape,value),inner_shape);
    make_equation (make_application (b.contents,value),graph_at)]))

let outer_realisation_with ~fibre_law ~tuple:(module Tuple : Tuple.S) prepared =
  let a = prepared.outer.Container.presentation and b = prepared.inner.Container.presentation in
  let source = Container.instantiate [b.value_type,to_type_variable a.parameter] prepared.outer
  and shapes = Container.instantiate [b.shape_type,to_type_variable a.parameter] prepared.outer in
  let c = prepared.presentation in
  let shape = make_variable ("shape",c.shape_type) in
  let graph = make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type))) in
  let inner_shape = make_variable ("inner_shape",b.shape_type) in
  let condition = Container.admissible c shape graph in
  let outer_graph = reconstructing_graph ~tuple:(module Tuple) prepared shape graph in
  let outer_shape = make_application (shapes.presentation.shape,shape) in
  let outer_goal = Container.admissible source.presentation outer_shape outer_graph in
  let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.pure_rewrite_conversion
      [Tuple.Product.fst_pair;Tuple.Product.snd_pair;Tuple.Product.pair_eta]) Matching.eta_conversion) in
  let by_normal = Conversion_proof.by_conversion normalize in
  let normal = normalize outer_goal in
  let p,body = destruct_forall (right_side (conclusion normal)) in
  let domain_goal,functional_goal = destruct_conjunction body in
  let outer_at = conversion_rule normalize (specialise p (specialise shape shapes.admissibility)) in
  let fibre = specialise_list [shape;graph;p;inner_shape] fibre_law in
  let fibre = modus_ponens fibre (assumption condition) in
  let member,_ = destruct_implication (conclusion fibre) in
  let fibres = conversion_rule normalize (generalise inner_shape (discharge member (existence (modus_ponens fibre (assumption member))))) in
  let separation = conversion_rule normalize (Container.separating prepared.inner) in
  let outer_domain = left_conjunct outer_at in
  let outer_exists,_ = destruct_equation (conclusion outer_domain) in
  let left,right = destruct_equation domain_goal in
  let value,nested_exists = destruct_exists left in
  let selected,properties = destruct_exists nested_exists in
  let member = left_conjunct (assumption properties) in
  let enabled = equality_modus_ponens outer_domain (exists outer_exists selected member) in
  let enabled = choose selected (assumption nested_exists) enabled in
  let enabled = choose value (assumption left) enabled in
  let forward = discharge left enabled in
  let selected = inner_shape in
  let member = right_side (conclusion (beta_normalise_conversion (make_application (operand outer_exists,selected)))) in
  let inner_exists = modus_ponens (specialise selected fibres) (assumption member) in
  let variable,inner_properties = destruct_exists (conclusion inner_exists) in
  let witness = variant (free_variables left @ free_variables right @ [selected]) variable in
  let inner_properties = substitute [witness,to_variable variable] inner_properties in
  let nested_goal = substitute [witness,to_variable value] nested_exists in
  let nested = exists nested_goal selected (conj (assumption member) (assumption inner_properties)) in
  let realised = exists left witness nested in
  let realised = choose witness inner_exists realised in
  let realised = choose selected (equality_modus_ponens (sym outer_domain) (assumption right)) realised in
  let domain = implication_antisymmetry_rule forward (discharge right realised) in
  let values,functional_body = strip_forall functional_goal in
  let left_value,right_value = match values with [left;right] -> left,right | _ -> assert false in
  let premise,_ = destruct_implication functional_body in
  let left_exists,right_exists = destruct_conjunction premise in
  let left_shape,left_properties = destruct_exists left_exists in
  let right_shape,right_properties = destruct_exists right_exists in
  let renamed = variant (left_shape :: free_variables premise) right_shape in
  let right_properties = substitute [renamed,to_variable right_shape] right_properties in
  let left_properties = conjuncts (assumption left_properties)
  and right_properties = conjuncts (assumption right_properties) in
  let matching = modus_ponens (specialise_list [left_shape;renamed] (right_conjunct outer_at))
      (conj (Internal_error.nth left_properties 0) (Internal_error.nth right_properties 0)) in
  let same_shape = transitivity (Internal_error.nth left_properties 1) (transitivity matching (sym (Internal_error.nth right_properties 1))) in
  let same_contents = transitivity (Internal_error.nth left_properties 2) (sym (Internal_error.nth right_properties 2)) in
  let separated = specialise_list [left_value;right_value] separation in
  let separation_premise,_ = destruct_implication (conclusion separated) in
  let equal = modus_ponens separated (by_normal separation_premise (conj same_shape same_contents)) in
  let equal = choose renamed (right_conjunct (assumption premise)) equal in
  let equal = choose left_shape (left_conjunct (assumption premise)) equal in
  let functional = generalise_list values (discharge premise equal) in
  let admissible = by_normal outer_goal (generalise p (conj domain functional)) in
  let unique = modus_ponens (specialise_list [outer_shape;outer_graph] source.representation) admissible in
  generalise_list [shape;graph] (discharge condition unique)

let outer_realisation ~tuple prepared =
  outer_realisation_with ~fibre_law:(fibre_realisation ~tuple prepared) ~tuple prepared

let reconstruction_shape_with ~fibre_law ~tuple:(module Tuple : Tuple.S) prepared =
  let a = prepared.outer.Container.presentation and b = prepared.inner.Container.presentation in
  let source = Container.instantiate [b.value_type,to_type_variable a.parameter] prepared.outer
  and shapes = Container.instantiate [b.shape_type,to_type_variable a.parameter] prepared.outer in
  let c = prepared.presentation in
  let shape = make_variable ("shape",c.shape_type) and value = make_variable ("value",c.value_type) in
  let graph = make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type))) in
  let outer_graph = reconstructing_graph ~tuple:(module Tuple) prepared shape graph in
  let condition = Container.admissible c shape graph in
  let property = make_conjunction (make_equation (make_application (source.presentation.shape,value),make_application (shapes.presentation.shape,shape)),
      make_equation (make_application (source.presentation.contents,value),outer_graph)) in
  let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.pure_rewrite_conversion
      [Tuple.Product.fst_pair;Tuple.Product.snd_pair;Tuple.Product.pair_eta]) Matching.eta_conversion) in
  let by_normal = Conversion_proof.by_conversion normalize in
  let mapped = make_application (c.shape,value) in
  let p = make_variable ("outer_position",a.position_type) and z = make_variable ("inner_shape",b.shape_type) in
  let map_shape,map_contents = conjunct_pair (specialise_list [b.shape;value] prepared.computation) in
  let property_shape,property_contents = conjunct_pair (assumption property) in
  let map_at = conversion_rule normalize (apply_to_theorem (apply_to_theorem map_contents p) z) in
  let source_at witness = conversion_rule normalize (apply_to_theorem (apply_to_theorem property_contents p) witness) in
  let left = make_applications (shapes.presentation.contents,[mapped;p;z])
  and right = make_applications (shapes.presentation.contents,[shape;p;z]) in
  let mapped_members = equality_modus_ponens map_at (conversion_rule normalize (assumption left)) in
  let witness,mapped_properties = destruct_exists (conclusion mapped_members) in
  let source_member,z_equal = conjunct_pair (assumption mapped_properties) in
  let reconstructed = equality_modus_ponens (source_at witness) source_member in
  let original,reconstructed_properties = destruct_exists (conclusion reconstructed) in
  let selected = variant (witness :: free_variables left @ free_variables right @ free_variables property) original in
  let reconstructed_properties = substitute [selected,to_variable original] reconstructed_properties in
  let properties = conjuncts (assumption reconstructed_properties) in
  let matching = transitivity z_equal (Internal_error.nth properties 1) in
  let at_selected = apply_to_term (operator right) (sym matching) in
  let required,_ = destruct_equation (conclusion at_selected) in
  let at_right = equality_modus_ponens at_selected (by_normal required (Internal_error.nth properties 0)) in
  let at_right = choose selected reconstructed at_right in
  let at_right = choose witness mapped_members at_right in
  let forward = discharge left (by_normal right at_right) in
  let fibre = modus_ponens (specialise_list [shape;graph;p;z] fibre_law) (assumption condition) in
  let member,_ = destruct_implication (conclusion fibre) in
  let inner_exists = existence (modus_ponens fibre (by_normal member (assumption right))) in
  let witness,inner_properties = destruct_exists (conclusion inner_exists) in
  let witness = variant (free_variables left @ free_variables right @ free_variables property) witness in
  let original,_ = destruct_exists (conclusion inner_exists) in
  let inner_properties = substitute [witness,to_variable original] inner_properties in
  let inner_proof = assumption inner_properties in
  let reconstruction_goal = right_side (conclusion (source_at witness)) in
  let selected,reconstruction_body = destruct_exists reconstruction_goal in
  let reconstructed = exists reconstruction_goal z (by_normal (substitute [z,to_variable selected] reconstruction_body)
      (conj (assumption right) inner_proof)) in
  let source_member = equality_modus_ponens (sym (source_at witness)) reconstructed in
  let mapped_goal = right_side (conclusion map_at) in
  let mapped_variable,mapped_body = destruct_exists mapped_goal in
  let mapped_member = exists mapped_goal witness (by_normal (substitute [witness,to_variable mapped_variable] mapped_body)
      (conj source_member (sym (left_conjunct inner_proof)))) in
  let at_left = by_normal left (equality_modus_ponens (sym map_at) mapped_member) in
  let at_left = choose witness inner_exists at_left in
  let pointwise = implication_antisymmetry_rule forward (discharge right at_left) in
  let contents = abstraction_congruence p (abstraction_congruence z pointwise) in
  let shape_equal = transitivity (conversion_rule normalize map_shape) (conversion_rule normalize property_shape) in
  let separation = specialise_list [mapped;shape] (Container.separating shapes) in
  let premise,_ = destruct_implication (conclusion separation) in
  let equal = modus_ponens separation (by_normal premise (conj shape_equal contents)) in
  generalise_list [shape;graph;value] (discharge condition (discharge property equal))

let reconstruction_shape ~tuple prepared =
  reconstruction_shape_with ~fibre_law:(fibre_realisation ~tuple prepared) ~tuple prepared

let reconstruction_contents_with ~fibre_law ~tuple:(module Tuple : Tuple.S) prepared =
  let a = prepared.outer.Container.presentation and b = prepared.inner.Container.presentation in
  let source = Container.instantiate [b.value_type,to_type_variable a.parameter] prepared.outer
  and shapes = Container.instantiate [b.shape_type,to_type_variable a.parameter] prepared.outer in
  let c = prepared.presentation in
  let shape = make_variable ("shape",c.shape_type) and value = make_variable ("value",c.value_type) in
  let graph = make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type))) in
  let outer_graph = reconstructing_graph ~tuple:(module Tuple) prepared shape graph in
  let condition = Container.admissible c shape graph in
  let property = make_conjunction (make_equation (make_application (source.presentation.shape,value),make_application (shapes.presentation.shape,shape)),
      make_equation (make_application (source.presentation.contents,value),outer_graph)) in
  let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.pure_rewrite_conversion
      [Tuple.Product.fst_pair;Tuple.Product.snd_pair;Tuple.Product.pair_eta]) Matching.eta_conversion) in
  let by_normal = Conversion_proof.by_conversion normalize in
  let position = make_variable ("position",c.position_type) and x = make_variable ("x",c.parameter) in
  let p = Tuple.mk_fst position and q = Tuple.mk_snd position in
  let left = make_applications (c.contents,[value;position;x]) and right = make_applications (graph,[position;x]) in
  let left_normal = normalize left in
  let property_contents = right_conjunct (assumption property) in
  let source_at witness = conversion_rule normalize (apply_to_theorem (apply_to_theorem property_contents p) witness) in
  let members = equality_modus_ponens left_normal (assumption left) in
  let original,properties = destruct_exists (conclusion members) in
  let witness = variant (free_variables left @ free_variables right @ free_variables property) original in
  let properties = substitute [witness,to_variable original] properties in
  let source_member,inner_point = conjunct_pair (assumption properties) in
  let reconstructed = equality_modus_ponens (source_at witness) source_member in
  let original,properties = destruct_exists (conclusion reconstructed) in
  let selected = variant (witness :: free_variables left @ free_variables right @ free_variables property) original in
  let properties = substitute [selected,to_variable original] properties in
  let inner_contents = Internal_error.nth (conjuncts (assumption properties)) 2 in
  let at_point = conversion_rule normalize (apply_to_theorem (apply_to_theorem inner_contents q) x) in
  let observed = equality_modus_ponens at_point inner_point in
  let observed = choose selected reconstructed observed in
  let observed = choose witness members observed in
  let forward = discharge left (by_normal right observed) in
  let composite_at = conversion_rule normalize (specialise position (assumption condition)) in
  let domain = left_conjunct composite_at in
  let domain_exists,_ = destruct_equation (conclusion domain) in
  let enabled = equality_modus_ponens domain (exists domain_exists x (by_normal right (assumption right))) in
  let original,enabled_properties = destruct_exists (conclusion enabled) in
  let selected = variant (free_variables left @ free_variables right @ free_variables property) original in
  let enabled_properties = substitute [selected,to_variable original] enabled_properties in
  let member = left_conjunct (assumption enabled_properties) in
  let fibre = modus_ponens (specialise_list [shape;graph;p;selected] fibre_law) (assumption condition) in
  let expected_member,_ = destruct_implication (conclusion fibre) in
  let inner_exists = existence (modus_ponens fibre (by_normal expected_member member)) in
  let original,inner_properties = destruct_exists (conclusion inner_exists) in
  let witness = variant (selected :: free_variables left @ free_variables right @ free_variables property) original in
  let inner_properties = substitute [witness,to_variable original] inner_properties in
  let inner_proof = assumption inner_properties in
  let reconstruction_goal = right_side (conclusion (source_at witness)) in
  let bound,reconstruction_body = destruct_exists reconstruction_goal in
  let reconstructed = exists reconstruction_goal selected (by_normal (substitute [selected,to_variable bound] reconstruction_body)
      (conj member inner_proof)) in
  let source_member = equality_modus_ponens (sym (source_at witness)) reconstructed in
  let at_point = conversion_rule normalize (apply_to_theorem (apply_to_theorem (right_conjunct inner_proof) q) x) in
  let inner_point = equality_modus_ponens (sym at_point) (by_normal (right_side (conclusion at_point)) (assumption right)) in
  let witness_goal = right_side (conclusion left_normal) in
  let bound,witness_body = destruct_exists witness_goal in
  let members = exists witness_goal witness (by_normal (substitute [witness,to_variable bound] witness_body) (conj source_member inner_point)) in
  let observed = equality_modus_ponens (sym left_normal) members in
  let observed = choose witness inner_exists observed in
  let observed = choose selected enabled observed in
  let pointwise = implication_antisymmetry_rule forward (discharge right observed) in
  let contents = abstraction_congruence position (abstraction_congruence x pointwise) in
  let expected = make_equation (make_application (c.contents,value),graph) in
  generalise_list [shape;graph;value] (discharge condition (discharge property (by_normal expected contents)))

let reconstruction_contents ~tuple prepared =
  reconstruction_contents_with ~fibre_law:(fibre_realisation ~tuple prepared) ~tuple prepared

let source_fibres ~tuple:(module Tuple : Tuple.S) prepared =
  let a = prepared.outer.Container.presentation and b = prepared.inner.Container.presentation in
  let source = Container.instantiate [b.value_type,to_type_variable a.parameter] prepared.outer
  and shapes = Container.instantiate [b.shape_type,to_type_variable a.parameter] prepared.outer in
  let c = prepared.presentation in
  let shape = make_variable ("shape",c.shape_type) and value = make_variable ("value",c.value_type) in
  let graph = make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type))) in
  let p = make_variable ("outer_position",a.position_type) and inner = make_variable ("inner_value",b.value_type) in
  let q = make_variable ("inner_position",b.position_type) and x = make_variable ("x",b.parameter) in
  let property = make_conjunction (make_equation (make_application (c.shape,value),shape),make_equation (make_application (c.contents,value),graph)) in
  let member = make_applications (source.presentation.contents,[value;p;inner]) in
  let property_shape,property_contents = conjunct_pair (assumption property) in
  let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.pure_rewrite_conversion
      [Tuple.Product.fst_pair;Tuple.Product.snd_pair;Tuple.Product.pair_eta]) Matching.eta_conversion) in
  let by_normal = Conversion_proof.by_conversion normalize in
  let _,map_contents = conjunct_pair (specialise_list [b.shape;value] prepared.computation) in
  let inner_shape = make_application (b.shape,inner) in
  let map_at = conversion_rule normalize (apply_to_theorem (apply_to_theorem map_contents p) inner_shape) in
  let mapped_goal = right_side (conclusion map_at) in
  let witness,mapped_body = destruct_exists mapped_goal in
  let mapped_member = exists mapped_goal inner (by_normal (substitute [inner,to_variable witness] mapped_body)
      (conj (assumption member) (reflexive inner_shape))) in
  let at_mapped = equality_modus_ponens (sym map_at) mapped_member in
  let output = make_variable ("output",c.shape_type) in
  let at_shape = make_abstraction (output,make_applications (shapes.presentation.contents,[output;p;inner_shape])) in
  let observed = conversion_rule normalize (apply_to_term at_shape property_shape) in
  let shape_member = equality_modus_ponens observed at_mapped in
  let left = make_applications (b.contents,[inner;q;x]) and right = make_applications (graph,[Tuple.mk_pair p q;x]) in
  let point = make_applications (c.contents,[value;Tuple.mk_pair p q;x]) in
  let point_normal = normalize point in
  let point_goal = right_side (conclusion point_normal) in
  let witness,point_body = destruct_exists point_goal in
  let witnessed = exists point_goal inner (by_normal (substitute [inner,to_variable witness] point_body)
      (conj (assumption member) (assumption left))) in
  let at_composite = equality_modus_ponens (sym point_normal) witnessed in
  let point_equation = conversion_rule normalize (apply_to_theorem (apply_to_theorem property_contents (Tuple.mk_pair p q)) x) in
  let at_graph = equality_modus_ponens point_equation (conversion_rule normalize at_composite) in
  let forward = discharge left (by_normal right at_graph) in
  let at_composite = equality_modus_ponens (sym point_equation) (by_normal (right_side (conclusion point_equation)) (assumption right)) in
  let members = by_normal point_goal at_composite in
  let original,properties = destruct_exists (conclusion members) in
  let witness = variant (inner :: free_variables left @ free_variables right @ free_variables property @ free_variables member) original in
  let properties = substitute [witness,to_variable original] properties in
  let other_member,other_point = conjunct_pair (assumption properties) in
  let outer_at = beta_rule (specialise p (specialise value source.admissibility)) in
  let functionality = specialise_list [inner;witness] (right_conjunct outer_at) in
  let premise,_ = destruct_implication (conclusion functionality) in
  let equal = modus_ponens functionality (by_normal premise (conj (assumption member) other_member)) in
  let argument = make_variable ("argument",b.value_type) in
  let at_inner = make_abstraction (argument,make_applications (b.contents,[argument;q;x])) in
  let transported = conversion_rule normalize (apply_to_term at_inner equal) in
  let at_inner = equality_modus_ponens (sym transported) other_point in
  let at_inner = choose witness members at_inner in
  let pointwise = implication_antisymmetry_rule forward (discharge right (by_normal left at_inner)) in
  let contents = abstraction_congruence q (abstraction_congruence x pointwise) in
  let restricted = make_abstractions ([q;x],right) in
  let contents = by_normal (make_equation (make_application (b.contents,inner),restricted)) contents in
  let result = conj shape_member contents in
  generalise_list [shape;graph;value;p;inner] (discharge property (discharge member result))

let reconstruction_complete_with ~source_law ~tuple:(module Tuple : Tuple.S) prepared =
  let a = prepared.outer.Container.presentation and b = prepared.inner.Container.presentation in
  let source = Container.instantiate [b.value_type,to_type_variable a.parameter] prepared.outer
  and shapes = Container.instantiate [b.shape_type,to_type_variable a.parameter] prepared.outer in
  let c = prepared.presentation in
  let shape = make_variable ("shape",c.shape_type) and value = make_variable ("value",c.value_type) in
  let graph = make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type))) in
  let outer_graph = reconstructing_graph ~tuple:(module Tuple) prepared shape graph in
  let property = make_conjunction (make_equation (make_application (c.shape,value),shape),make_equation (make_application (c.contents,value),graph)) in
  let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.pure_rewrite_conversion
      [Tuple.Product.fst_pair;Tuple.Product.snd_pair;Tuple.Product.pair_eta]) Matching.eta_conversion) in
  let by_normal = Conversion_proof.by_conversion normalize in
  let shape_equal = left_conjunct (assumption property) in
  let map_shape,map_contents = conjunct_pair (specialise_list [b.shape;value] prepared.computation) in
  let outer_shape_equal = conversion_rule normalize (apply_to_term shapes.presentation.shape shape_equal) in
  let source_shape = transitivity (sym (conversion_rule normalize map_shape)) outer_shape_equal in
  let p = make_variable ("outer_position",a.position_type) and inner = make_variable ("inner_value",b.value_type) in
  let left = make_applications (source.presentation.contents,[value;p;inner])
  and right = make_applications (outer_graph,[p;inner]) in
  let fibres = modus_ponens (specialise_list [shape;graph;value;p;inner] source_law) (assumption property) in
  let actual = modus_ponens fibres (assumption left) in
  let inner_shape = make_application (b.shape,inner) in
  let right_normal = normalize right in
  let reconstruction_goal = right_side (conclusion right_normal) in
  let bound,reconstruction_body = destruct_exists reconstruction_goal in
  let reconstructed = exists reconstruction_goal inner_shape (by_normal (substitute [inner_shape,to_variable bound] reconstruction_body)
      (conj (left_conjunct actual) (conj (reflexive inner_shape) (right_conjunct actual)))) in
  let forward = discharge left (equality_modus_ponens (sym right_normal) reconstructed) in
  let reconstructed = equality_modus_ponens right_normal (assumption right) in
  let original,properties = destruct_exists (conclusion reconstructed) in
  let selected = variant (inner :: free_variables left @ free_variables right @ free_variables property) original in
  let properties = substitute [selected,to_variable original] properties in
  let properties = conjuncts (assumption properties) in
  let output = make_variable ("output",c.shape_type) in
  let at_shape = make_abstraction (output,make_applications (shapes.presentation.contents,[output;p;selected])) in
  let observed = conversion_rule normalize (apply_to_term at_shape shape_equal) in
  let mapped = equality_modus_ponens (sym observed) (conversion_rule normalize (Internal_error.nth properties 0)) in
  let map_at = conversion_rule normalize (apply_to_theorem (apply_to_theorem map_contents p) selected) in
  let members = equality_modus_ponens map_at mapped in
  let original,mapped_properties = destruct_exists (conclusion members) in
  let other = variant (selected :: inner :: free_variables left @ free_variables right @ free_variables property) original in
  let mapped_properties = substitute [other,to_variable original] mapped_properties in
  let other_member,other_shape = conjunct_pair (assumption mapped_properties) in
  let fibres = modus_ponens (specialise_list [shape;graph;value;p;other] source_law) (assumption property) in
  let expected_member,_ = destruct_implication (conclusion fibres) in
  let actual_other = modus_ponens fibres (by_normal expected_member other_member) in
  let same_shape = transitivity (Internal_error.nth properties 1) other_shape in
  let same_contents = transitivity (Internal_error.nth properties 2) (sym (conversion_rule normalize (right_conjunct actual_other))) in
  let separation = specialise_list [inner;other] (Container.separating prepared.inner) in
  let premise,_ = destruct_implication (conclusion separation) in
  let equal = modus_ponens separation (by_normal premise (conj same_shape same_contents)) in
  let argument = make_variable ("argument",b.value_type) in
  let at_source = make_abstraction (argument,make_applications (source.presentation.contents,[value;p;argument])) in
  let transported = conversion_rule normalize (apply_to_term at_source (sym equal)) in
  let member = equality_modus_ponens transported other_member in
  let member = choose other members member in
  let member = choose selected reconstructed member in
  let pointwise = implication_antisymmetry_rule forward (discharge right (by_normal left member)) in
  let contents = abstraction_congruence p (abstraction_congruence inner pointwise) in
  let expected_shape = make_equation (make_application (source.presentation.shape,value),make_application (shapes.presentation.shape,shape)) in
  let expected_contents = make_equation (make_application (source.presentation.contents,value),outer_graph) in
  let result = conj (by_normal expected_shape source_shape) (by_normal expected_contents contents) in
  generalise_list [shape;graph;value] (discharge property result)

let reconstruction_complete ~tuple prepared =
  reconstruction_complete_with ~source_law:(source_fibres ~tuple prepared) ~tuple prepared

let certify ~tuple signature prepared =
  let _,goal = Container.obligations prepared.obligations in
  let shape,body = destruct_forall goal in
  let graph,body = destruct_forall body in
  let condition,unique_goal = destruct_implication body in
  let value,property = destruct_unique_exists unique_goal in
  let fibre_law = fibre_realisation ~tuple prepared
  and source_law = source_fibres ~tuple prepared in
  let outer_unique = modus_ponens (specialise_list [shape;graph] (outer_realisation_with ~fibre_law ~tuple prepared)) (assumption condition) in
  let outer_value,outer_property = destruct_unique_exists (conclusion outer_unique) in
  let outer_property = substitute [value,to_variable outer_value] outer_property in
  let normalize = Conversion_proof.beta_eta in
  let by_normal = Conversion_proof.by_conversion normalize in
  let reconstruct theorem = modus_ponens (modus_ponens (specialise_list [shape;graph;value] theorem) (assumption condition)) (assumption outer_property) in
  let shape_equal = reconstruct (reconstruction_shape_with ~fibre_law ~tuple prepared)
  and contents_equal = reconstruct (reconstruction_contents_with ~fibre_law ~tuple prepared) in
  let forward = discharge outer_property (by_normal property (conj shape_equal contents_equal)) in
  let inverse = modus_ponens (specialise_list [shape;graph;value] (reconstruction_complete_with ~source_law ~tuple prepared)) (assumption property) in
  let inverse = discharge property (by_normal outer_property inverse) in
  let predicates = abstraction_congruence value (implication_antisymmetry_rule forward inverse) in
  let predicates = by_normal (make_equation (operand (conclusion outer_unique),operand unique_goal)) predicates in
  let unique = equality_modus_ponens (apply_to_term (operator unique_goal) predicates) outer_unique in
  let representation = generalise_list [shape;graph] (discharge condition unique) in
  Container.certify signature prepared.obligations prepared.admissibility representation
