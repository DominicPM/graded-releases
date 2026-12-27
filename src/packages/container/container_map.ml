[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

type t = { target_parameter : simple_type; constant : term; computation : thm }

let computation_statement (source : Container.presentation) (target : Container.presentation) constant =
  let f = make_variable ("f",make_function_type (source.parameter,target.parameter))
  and value = make_variable ("value",source.value_type) in
  let mapped = make_applications (constant,[f;value]) in
  make_iterated_forall ([f;value],make_conjunction (
    make_equation (make_application (target.shape,mapped),make_application (source.shape,value)),
    make_equation (make_application (target.contents,mapped),Container_graph.transport f (make_application (source.contents,value)))))

let certify signature container ~target_parameter ~constant ~computation =
  let c = container.Container.presentation in
  if not (is_type_variable target_parameter) || type_member target_parameter
      (type_variables c.value_type @ type_variables c.shape_type @ type_variables c.position_type @ [c.parameter]) then
    invalid_arg "container: a supplied map needs an independent target type variable";
  let target = Container.instantiate [target_parameter,to_type_variable c.parameter] container in
  let f = make_variable ("f",make_function_type (c.parameter,target_parameter)) in
  let expected_type = make_function_type (type_of f,make_function_type (c.value_type,target.presentation.value_type)) in
  if not (Signature.admits_term signature constant && free_variables constant = [] && type_equal (type_of constant) expected_type) then
    invalid_arg "container: a supplied map must be a closed operation of the required type";
  let expected = computation_statement c target.presentation constant in
  let normalize = Conversion_proof.beta_eta in
  let normal = normalize expected and supplied = conversion_rule normalize computation in
  if not (alpha_equal (snd (destruct_equation (conclusion normal))) (conclusion supplied)) then
    Refusal.refuse ("container: the computation law supplied for the map"
              ^ (if is_constant constant then " " ^ fst (destruct_constant constant) else "")
              ^ " does not state its computation through the container's graph");
  let computation = equality_modus_ponens (sym normal) supplied in
  let goal = Tactics.mk_goal ~bound:(grade computation) expected in
  let computation = Proof_state.certify signature goal ~operation:"container map computation" computation in
  {target_parameter;constant;computation}

let define environment ~name container = Environment.transaction environment (fun () ->
  let p = container.Container.presentation in
  let used = List.map destruct_type_variable
      (type_variables p.value_type @ type_variables p.shape_type @ type_variables p.position_type @ [p.parameter]) in
  let rec fresh name = if List.mem name used then fresh (name ^ "'") else name in
  let target_parameter = make_type_variable (fresh "β") in
  let f = make_variable ("f",make_function_type (p.parameter,target_parameter)) in
  let value = make_variable ("value",p.value_type) in
  let unique = Container.map_unique container f value in
  let specification = Schemas.unique_skolem [f;value] (generalise_list [f;value] unique) in
  let selected,property = destruct_unique_exists (conclusion specification) in
  (* A vacuous graph may mention a fixed position type absent from the map's
     operation type. Erase that dependence by checked logical rewriting before
     specification, then reconstruct the original graph computation. *)
  let normalize =
    if List.for_all (fun ty -> type_member ty (type_variables (type_of selected))) (term_type_variables property)
    then all_conversion else Rewrite.rewrite_conversion [] in
  let specification = conversion_rule normalize specification in
  (* A presentation may retain an opaque index type that the operation's
     value type does not mention. Keep each such parameter in the declared
     constant's type through a predicate argument, rather than erasing it
     from the specification. Predicates have the canonical closed value
     [λ_. ⊤] even when their domain is empty. Unique Skolemisation proves
     the operation at every argument; applying those closed predicates
     recovers exactly the requested operation and computation law. *)
  let phantom = List.filter (fun ty -> not (type_member ty (type_variables (type_of selected))))
      (term_type_variables (conclusion specification)) in
  let parameters = List.mapi (fun i ty ->
      make_variable ("index_type_" ^ string_of_int i,make_function_type (ty,prop_type))) phantom in
  let witnesses = List.map (fun ty -> make_abstraction (make_variable ("index",ty),truth_term)) phantom in
  let specification = if parameters = [] then specification
    else Schemas.unique_skolem parameters (generalise_list parameters specification) in
  let computation = Environment.declare environment (fun signature -> new_specification signature
      (Ident.to_string name) specification) in
  let constant = make_applications (make_constant (Environment.signature environment) (Ident.to_string name,[]),witnesses) in
  let computation = specialise_list witnesses computation in
  let expected = substitute [constant,to_variable selected] property in
  let computation = equality_modus_ponens (sym (normalize expected)) computation in
  {target_parameter;constant;computation})

let constant_equation mapping =
  let variables,law = specialise_all_variables [] mapping.computation in
  let shape = beta_rule (left_conjunct law) in
  let expected = make_equation (make_applications (mapping.constant,variables),Internal_error.nth variables 1) in
  if not (alpha_equal (conclusion shape) expected) then
    invalid_arg "container: this map does not have the canonical constant presentation";
  generalise_list variables shape

let identity_equation container mapping =
  let c = container.Container.presentation in
  let variables,law = specialise_all_variables [] mapping.computation in
  let f = Internal_error.nth variables 0 and value = Internal_error.nth variables 1 in
  let target = Container.instantiate [mapping.target_parameter,to_type_variable c.parameter] container in
  let mapped = make_applications (mapping.constant,[f;value]) in
  let candidate = make_application (f,value) in
  let separated = specialise_list [mapped;candidate] (Container.separating target) in
  let properties,_ = destruct_implication (conclusion separated) in
  let expected_shape,expected_contents = destruct_conjunction properties in
  let by_beta expected theorem = equality_modus_ponens (sym (beta_normalise_conversion expected)) (beta_rule theorem) in
  let shape = by_beta expected_shape (left_conjunct law) in
  let position = make_variable ("position",c.position_type) and child = make_variable ("child",mapping.target_parameter) in
  let contents = beta_rule (apply_to_theorem (apply_to_theorem (right_conjunct law) position) child) in
  let contents = conversion_rule (top_depth_conversion Quantifier_conversion.exists_leaf_conversion) contents in
  let contents = Rewrite.pure_rewrite_rule [Schemas.eta_ax]
      (abstraction_congruence position (abstraction_congruence child contents)) in
  let contents = by_beta expected_contents contents in
  generalise_list variables (modus_ponens separated (conj shape contents))

let function_equation ~tuple:(module Tuple : Tuple.S) container mapping ~component =
  let c = container.Container.presentation in
  let variables,law = specialise_all_variables [] mapping.computation in
  let f = Internal_error.nth variables 0 and value = Internal_error.nth variables 1 in
  let domain,_ = destruct_function_type c.value_type in
  let index = make_variable ("index",domain) and position = make_variable ("position",c.position_type) in
  let child = make_variable ("child",mapping.target_parameter) in
  let replacement = [mapping.target_parameter,to_type_variable component.target_parameter] in
  let component_constant = instantiate replacement component.constant in
  let component_law = instantiate_type_variables replacement component.computation in
  let map_at index = make_applications (component_constant,[f;make_application (value,index)]) in
  let candidate = make_abstraction (index,map_at index) in
  let mapped = make_applications (mapping.constant,[f;value]) in
  let target = Container.instantiate [mapping.target_parameter,to_type_variable c.parameter] container in
  let separated = specialise_list [mapped;candidate] (Container.separating target) in
  let properties,_ = destruct_implication (conclusion separated) in
  let expected_shape,expected_contents = destruct_conjunction properties in
  (* Rebuilding graph equality contracts its pointwise lambdas by eta. Apply
     the same normalisation to the expected graph of the function candidate. *)
  let normalize = then_conversion beta_normalise_conversion
      (then_conversion (Rewrite.pure_rewrite_conversion (Schemas.eta_ax :: Tuple.rewrites)) beta_normalise_conversion) in
  let by_normal = Conversion_proof.by_conversion normalize in
  let component_shape = left_conjunct (specialise_list [f;make_application (value,index)] component_law) in
  let shape = transitivity (left_conjunct law) (sym (abstraction_congruence index component_shape)) in
  let shape = by_normal expected_shape shape in
  let point = conversion_rule normalize (apply_to_theorem (apply_to_theorem (right_conjunct law) position) child) in
  let component_contents = right_conjunct (specialise_list [f;make_application (value,Tuple.mk_fst position)] component_law) in
  let component_point = conversion_rule normalize
      (apply_to_theorem (apply_to_theorem component_contents (Tuple.mk_snd position)) child) in
  let point = transitivity point (sym component_point) in
  let contents = Rewrite.pure_rewrite_rule [Schemas.eta_ax]
      (abstraction_congruence position (abstraction_congruence child point)) in
  let contents = by_normal expected_contents contents in
  generalise_list variables (modus_ponens separated (conj shape contents))

let datatype_equations prepared mapping =
  let c = prepared.Container_datatype.presentation in
  let substitution = [mapping.target_parameter,to_type_variable c.parameter] in
  let target = substitute_types substitution c.value_type in
  let f = make_variable ("f",make_function_type (c.parameter,mapping.target_parameter)) in
  let source_rules = prepared.equations @ prepared.position_rules in
  let target_rules = List.map (instantiate_type_variables substitution) source_rules in
  let separation = instantiate_type_variables substitution (Container_datatype.separating prepared) in
  List.map (fun (constructor : Datatype.constructor) ->
    let arguments = List.mapi (fun i -> function
      | Datatype.Field ty -> make_variable ("argument" ^ string_of_int i,ty)
      | Rec | Nested _ -> assert false) constructor.arguments in
    let source = make_applications (constructor.constant,arguments) in
    let target_arguments = List.map (fun argument ->
      if type_equal (type_of argument) c.parameter then make_application (f,argument) else argument) arguments in
    let candidate = make_applications (instantiate substitution constructor.constant,target_arguments) in
    assert (type_equal (type_of candidate) target);
    let mapped = make_applications (mapping.constant,[f;source]) in
    let unique = specialise_list [mapped;candidate] separation in
    let goal,_ = destruct_implication (conclusion unique) in
    let map_law = specialise_list [f;source] mapping.computation in
    let shape,contents = conjunct_pair map_law in
    let shape_goal,contents_goal = destruct_conjunction goal in
    let rules = source_rules @ target_rules in
    let shape_proof = Rewrite.rewrite_rule rules shape in
    let shape_normal = Rewrite.rewrite_conversion rules shape_goal in
    let shape_proof = equality_modus_ponens (sym shape_normal) shape_proof in
    let position = make_variable ("position",c.position_type) in
    let child = make_variable ("child",mapping.target_parameter) in
    let pointwise = beta_rule (apply_to_theorem (apply_to_theorem contents position) child) in
    let expected = beta_rule (apply_to_theorem (apply_to_theorem (assumption contents_goal) position) child) |> conclusion in
    let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem))
        (grade pointwise) rules in
    let equal = Tactics.prove ~bound expected Tactics.(
      conv_tac (Rewrite.rewrite_conversion rules) >> Iprover.iprover ~depth:8 [Rewrite.rewrite_rule rules pointwise]) in
    let contents_proof = Rewrite.pure_rewrite_rule [Schemas.eta_ax] (abstraction_congruence position (abstraction_congruence child equal)) in
    generalise_list (f :: arguments) (modus_ponens unique (conj shape_proof contents_proof))) prepared.datatype.constructors

let product_equation ~tuple:(module Tuple : Tuple.S) product mapping ~left ~right =
  let container = product.Container_product.container in
  let c = container.presentation and a = product.left.presentation and b = product.right.presentation in
  let substitution = [mapping.target_parameter,to_type_variable c.parameter] in
  let target = Container.instantiate substitution container in
  let f = make_variable ("f",make_function_type (c.parameter,mapping.target_parameter)) in
  let u = make_variable ("left",a.value_type) and v = make_variable ("right",b.value_type) in
  let component (component : t) value =
    let replacement = [mapping.target_parameter,to_type_variable component.target_parameter] in
    let constant = instantiate replacement component.constant in
    make_applications (constant,[f;value]),instantiate_type_variables replacement component.computation in
  let left_image,left_computation = component left u
  and right_image,right_computation = component right v in
  let source = Tuple.mk_pair u v in
  let candidate = Tuple.mk_pair left_image right_image in
  let mapped = make_applications (mapping.constant,[f;source]) in
  let separated = specialise_list [mapped;candidate] (Container.separating target) in
  let properties,_ = destruct_implication (conclusion separated) in
  let shape_goal,contents_goal = destruct_conjunction properties in
  let aggregate_shape,aggregate_contents = conjunct_pair (specialise_list [f;source] mapping.computation) in
  let component_rules container theorem value =
    let shape,contents = conjunct_pair (specialise_list [f;value] theorem) in
    let position = make_variable ("position",container.Container.presentation.position_type) in
    let child = make_variable ("child",mapping.target_parameter) in
    let point = beta_rule (apply_to_theorem (apply_to_theorem contents position) child) in
    let left,_ = destruct_equation (conclusion point) in
    shape :: (if alpha_equal left falsity_term || alpha_equal left truth_term then [] else [generalise_list [position;child] point]) in
  let rules = aggregate_contents :: Tuple.rewrites @ product.equations @ List.map (instantiate_type_variables substitution) product.equations @
      component_rules product.left left_computation u @ component_rules product.right right_computation v in
  let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.rewrite_conversion rules) beta_normalise_conversion) in
  (* A component shape may itself be a lambda-defined product shape. Combine
     its checked equality before beta reduction rather than rewriting a
     normalised goal with the unreduced shape law. *)
  let left_shape = left_conjunct (specialise_list [f;u] left_computation)
  and right_shape = left_conjunct (specialise_list [f;v] right_computation) in
  let pair_function = operator (operator (Tuple.mk_pair (left_side (conclusion left_shape)) (left_side (conclusion right_shape)))) in
  let candidate_shape = application_congruence (apply_to_term pair_function left_shape) right_shape in
  let normalize_shape = binary_operands_conversion
      (then_conversion beta_normalise_conversion (then_conversion (Rewrite.pure_rewrite_conversion Tuple.rewrites) beta_normalise_conversion)) in
  let shape = transitivity (conversion_rule normalize_shape aggregate_shape) (sym (conversion_rule normalize_shape candidate_shape)) in
  let shape = equality_modus_ponens (sym (normalize_shape shape_goal)) shape in
  let position = make_variable ("position",c.position_type) and child = make_variable ("child",mapping.target_parameter) in
  let pointwise = beta_rule (apply_to_theorem (apply_to_theorem aggregate_contents position) child) in
  let expected = conclusion (beta_rule (apply_to_theorem (apply_to_theorem (assumption contents_goal) position) child)) in
  let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem))
      (grade pointwise) rules in
  let pointwise = generalise_list [position;child] pointwise in
  let equal = Tactics.prove ~bound (make_iterated_forall ([position;child],expected)) Tactics.(
    repeat gen_tac >> strip_assume_tac (specialise position product.positions.cases) >>
    assum_list (fun assumptions -> conv_tac beta_normalise_conversion >> rewrite_tac (assumptions @ rules) >>
      Iprover.iprover ~depth:4 [conversion_rule normalize pointwise])) in
  let contents = Rewrite.pure_rewrite_rule [Schemas.eta_ax]
      (abstraction_congruence position (abstraction_congruence child (specialise_list [position;child] equal))) in
  generalise_list [f;u;v] (modus_ponens separated (conj shape contents))

let identity_law container mapping =
  let c = container.Container.presentation in
  let x = make_variable ("x",c.parameter) and value = make_variable ("value",c.value_type) in
  let identity = make_abstraction (x,x) in
  let substitution = [c.parameter,to_type_variable mapping.target_parameter] in
  let constant = instantiate substitution mapping.constant in
  let mapped = make_applications (constant,[identity;value]) in
  let law = specialise_list [identity;value] (instantiate_type_variables substitution mapping.computation) in
  let separated = specialise_list [mapped;value] (Container.separating container) in
  let premise,_ = destruct_implication (conclusion separated) in
  let expected_shape,expected_contents = destruct_conjunction premise in
  let normalize = Conversion_proof.beta_eta in
  let by_normal = Conversion_proof.by_conversion normalize in
  let shape = by_normal expected_shape (left_conjunct law) in
  let contents = conversion_rule (operand_conversion normalize) (right_conjunct law) in
  let identity_graph = conversion_rule normalize (Container_graph.identity (make_application (c.contents,value))) in
  let contents = transitivity contents identity_graph in
  generalise value (modus_ponens separated (conj shape (by_normal expected_contents contents)))

let composition_law container mapping =
  let c = container.Container.presentation in
  (* Fixed indices can occur only in graph operations or in an applied
     map's prefix, without occurring in its public function type. *)
  let avoid = List.map destruct_type_variable (List.concat_map term_type_variables
      [c.shape;c.contents;c.enabled;mapping.constant]) in
  let rec fresh name = if List.mem name avoid then fresh (name ^ "'") else make_type_variable name in
  let intermediate = mapping.target_parameter and target_parameter = fresh "γ" in
  let f = make_variable ("f",make_function_type (c.parameter,intermediate))
  and g = make_variable ("g",make_function_type (intermediate,target_parameter)) in
  let value = make_variable ("value",c.value_type) and x = make_variable ("x",c.parameter) in
  let composite = make_abstraction (x,make_application (g,make_application (f,x))) in
  let inner = make_applications (mapping.constant,[f;value]) in
  let outer_substitution = [intermediate,to_type_variable c.parameter;target_parameter,to_type_variable mapping.target_parameter] in
  let outer = make_applications (instantiate outer_substitution mapping.constant,[g;inner]) in
  let composite_substitution = [target_parameter,to_type_variable mapping.target_parameter] in
  let direct = make_applications (instantiate composite_substitution mapping.constant,[composite;value]) in
  let inner_law = specialise_list [f;value] mapping.computation in
  let outer_law = specialise_list [g;inner] (instantiate_type_variables outer_substitution mapping.computation) in
  let direct_law = specialise_list [composite;value] (instantiate_type_variables composite_substitution mapping.computation) in
  let target = Container.instantiate [target_parameter,to_type_variable c.parameter] container in
  let separated = specialise_list [outer;direct] (Container.separating target) in
  let premise,_ = destruct_implication (conclusion separated) in
  let expected_shape,expected_contents = destruct_conjunction premise in
  let normalize = Conversion_proof.beta_eta in
  let by_normal = Conversion_proof.by_conversion normalize in
  let shape = transitivity (left_conjunct outer_law) (transitivity (left_conjunct inner_law) (sym (left_conjunct direct_law))) in
  let position = make_variable ("position",c.position_type) and child = make_variable ("child",target_parameter)
  and intermediate_child = make_variable ("intermediate_child",intermediate) in
  let graph = make_variable ("contents",type_of (left_side (conclusion (right_conjunct inner_law)))) in
  let transport = make_abstractions ([position;child],make_exists (intermediate_child,make_conjunction (
      make_applications (graph,[position;intermediate_child]),make_equation (child,make_application (g,intermediate_child))))) in
  let graph_equal = beta_rule (apply_to_term (make_abstraction (graph,transport)) (right_conjunct inner_law)) in
  let transported = transitivity (conversion_rule (operand_conversion beta_normalise_conversion) (right_conjunct outer_law)) graph_equal in
  let transported = conversion_rule (operand_conversion normalize) transported in
  let direct_contents = conversion_rule (operand_conversion normalize) (right_conjunct direct_law) in
  let graph_equal = conversion_rule normalize (Container_graph.composition f g (make_application (c.contents,value))) in
  let contents = transitivity transported (transitivity graph_equal (sym direct_contents)) in
  generalise_list [f;g;value] (modus_ponens separated (conj (by_normal expected_shape shape) (by_normal expected_contents contents)))

(* Generic map laws are proved once, for an opaque map satisfying the
   computation law between the opaque presentation and its instance at the
   target element type, and instantiated at each certified map. *)
let source = Container.generic and target = Container.generic_target

let generic_map = make_variable ("map",make_function_type (make_function_type (source.parameter,target.parameter),
    make_function_type (source.value_type,target.value_type)))

let generic_computation = computation_statement source target generic_map

let computation = assumption generic_computation

let map_law law = Container.generic_law (generalise generic_map (discharge generic_computation law))

let instantiate_map_law container mapping law =
  Container_proof.discharge_premise (specialise mapping.constant
    (Container.instantiate_law container ~target:mapping.target_parameter law)) mapping.computation

let position = make_variable ("position",source.position_type)
let x = make_variable ("x",source.parameter) and y = make_variable ("y",target.parameter)
let x' = variant [x] x

let source_at value element = make_applications (source.contents,[value;position;element])
let target_at value element = make_applications (target.contents,[value;position;element])

let mapped f value = make_applications (generic_map,[f;value])

let mapped_shape f value = left_conjunct (specialise_list [f;value] computation)

let mapped_contents_at f value =
  let contents = right_conjunct (specialise_list [f;value] computation) in
  beta_rule (apply_to_theorem (apply_to_theorem contents position) y)

let mapped_contents f value = generalise_list [position;y] (mapped_contents_at f value)

(* The image of a stored value is stored, and every stored value is an image. *)
let mapped_directions f value =
  let preimage,image = equality_implication_rule (mapped_contents_at f value) in
  generalise_list [position;y] preimage,generalise_list [position;y] image

(* Equal contents, from the inclusion proved in each direction by [included]
   (a proof of [∀position element. at left ⇒ at right]). *)
let contents_equal element left right included =
  Container_graph.extensionality position element (implication_antisymmetry_rule
    (specialise_list [position;element] (included left right)) (specialise_list [position;element] (included right left)))

let source_function name = make_variable (name,make_function_type (source.parameter,target.parameter))

let contents_map_law = Deferred.defer (fun () ->
  let f = source_function "f" and value = make_variable ("value",source.value_type) in
  map_law (generalise_list [f;value] (mapped_contents f value)))

let contents_map container mapping = instantiate_map_law container mapping (Deferred.force contents_map_law)

let congruence_assuming = Deferred.defer (fun () ->
  let f = source_function "f" and g = source_function "g" and value = make_variable ("value",source.value_type) in
  let agree = make_iterated_forall ([position;x],make_implication (source_at value x,
    make_equation (make_application (f,x),make_application (g,x)))) in
  let shapes = transitivity (mapped_shape f value) (sym (mapped_shape g value)) in
  let included first second = Container_proof.derive [mapped_contents first value;mapped_contents second value;assumption agree]
      (make_iterated_forall ([position;y],make_implication (target_at (mapped first value) y,target_at (mapped second value) y))) in
  let contents = contents_equal y f g included in
  let equal = modus_ponens (specialise_list [mapped f value;mapped g value] (Container.separating Container.generic_target_certificate))
      (conj shapes contents) in
  generalise_list [f;g;value] (discharge agree equal))

let congruence_law = Deferred.defer (fun () -> map_law (Deferred.force congruence_assuming))

let congruence container mapping = instantiate_map_law container mapping (Deferred.force congruence_law)

let member_congruence_law = Deferred.defer (fun () ->
  let f = source_function "f" and g = source_function "g" and value = make_variable ("value",source.value_type) in
  let agree = make_forall (x,make_implication (Container.member source x value,
    make_equation (make_application (f,x),make_application (g,x)))) in
  map_law (Container_proof.derive [Deferred.force congruence_assuming]
    (make_iterated_forall ([f;g;value],make_implication (agree,make_equation (mapped f value,mapped g value))))))

let member_congruence container mapping = instantiate_map_law container mapping (Deferred.force member_congruence_law)

let member_map_law = Deferred.defer (fun () ->
  let f = source_function "f" and value = make_variable ("value",source.value_type) in
  map_law (Container_proof.derive_law [generalise_list [f;value] (mapped_contents f value)]
    (make_iterated_forall ([f;y;value],make_equation (Container.member target y (mapped f value),
      make_exists (x,make_conjunction (Container.member source x value,make_equation (y,make_application (f,x)))))))))

let member_map container mapping = instantiate_map_law container mapping (Deferred.force member_map_law)

let injectivity g =
  let a = make_variable ("a",source.parameter) and b = make_variable ("b",source.parameter) in
  make_iterated_forall ([a;b],make_implication (
    make_equation (make_application (g,a),make_application (g,b)),make_equation (a,b)))

(* [∀a b. P a ⇒ P b ⇒ g a = g b ⇒ a = b]: [g] is injective on the values
   [predicate] holds of. *)
let injectivity_on predicate g =
  let a = make_variable ("a",source.parameter) and b = make_variable ("b",source.parameter) in
  make_iterated_forall ([a;b],make_implication (make_application (predicate,a),make_implication (
    make_application (predicate,b),make_implication (
      make_equation (make_application (g,a),make_application (g,b)),make_equation (a,b)))))

(* [∀position x. contents value position x ⇒ P x]: everything [value]
   stores satisfies [predicate]. *)
let stored_satisfy predicate value =
  make_iterated_forall ([position;x],make_implication (source_at value x,make_application (predicate,x)))

let source_predicate = make_variable ("P",make_function_type (source.parameter,prop_type))

let injective_on_assuming = Deferred.defer (fun () ->
  let g = source_function "g" and predicate = source_predicate in
  let left = make_variable ("left",source.value_type) and right = make_variable ("right",source.value_type) in
  let injective = injectivity_on predicate g and same = make_equation (mapped g left,mapped g right) in
  let left_stored = stored_satisfy predicate left and right_stored = stored_satisfy predicate right in
  let shapes = transitivity (sym (mapped_shape g left))
      (transitivity (apply_to_term target.shape (assumption same)) (mapped_shape g right)) in
  let same_contents = apply_to_term target.contents (assumption same) in
  let satisfied value element stored =
    beta_rule (modus_ponens (specialise_list [position;element]
      (assumption (if alpha_equal value left then left_stored else right_stored))) stored) in
  (* A value stored in one source has its image stored in the common image,
     which the other source stores at an equal value; both satisfy the
     predicate, on which [g] is injective, so they are the same. *)
  let included first second =
    let moved = if alpha_equal first left then same_contents else sym same_contents in
    let present = assumption (source_at first x) in
    let image = make_application (g,x) in
    let _,stored = mapped_directions g first and preimage,_ = mapped_directions g second in
    let stored = specialise_list [position;image] stored in
    let stored = modus_ponens stored (exists (fst (destruct_implication (conclusion stored))) x (conj present (reflexive image))) in
    let stored = equality_modus_ponens (apply_to_theorem (apply_to_theorem moved position) image) stored in
    let pair = make_conjunction (source_at second x',make_equation (image,make_application (g,x'))) in
    let other,equal = conjunct_pair (assumption pair) in
    let injective_at = beta_rule (specialise_list [x;x'] (assumption injective)) in
    let same = modus_ponens (modus_ponens (modus_ponens injective_at (satisfied first x present))
        (satisfied second x' other)) equal in
    let moved = choose x' (modus_ponens (specialise_list [position;image] preimage) stored)
        (substitution_rule [sym same] other) in
    generalise_list [position;x] (discharge (source_at first x) moved) in
  let contents = contents_equal x left right included in
  let equal = modus_ponens (specialise_list [left;right] (Container.separating Container.generic_certificate))
      (conj shapes contents) in
  generalise_list [predicate;g;left;right]
    (discharge injective (discharge left_stored (discharge right_stored (discharge same equal)))))

let injective_on_law = Deferred.defer (fun () -> map_law (Deferred.force injective_on_assuming))

let injective_on container mapping = instantiate_map_law container mapping (Deferred.force injective_on_law)

let lift_on_assuming = Deferred.defer (fun () ->
  let g = source_function "g" and predicate = source_predicate and value = make_variable ("value",target.value_type) in
  let injective = injectivity_on predicate g in
  let covered = make_iterated_forall ([position;y],make_implication (target_at value y,
    make_exists (x,make_conjunction (make_application (predicate,x),make_equation (make_application (g,x),y))))) in
  (* The preimage graph is admissible at the target shape: positions with
     contents have exactly one preimage satisfying the predicate, and other
     positions have none. *)
  let preimage_of element = make_conjunction (make_application (predicate,element),
      make_exists (y,make_conjunction (target_at value y,make_equation (make_application (g,element),y)))) in
  let graph = make_abstractions ([position;x],preimage_of x) in
  let shape = make_application (target.shape,value) in
  let into,onto,stored_unique = Container.admissibility_rules Container.generic_target_certificate value in
  let functional =
    let both = make_conjunction (preimage_of x,preimage_of x') in
    let first,second = conjunct_pair (assumption both) in
    let satisfied,first = conjunct_pair first and satisfied',second = conjunct_pair second in
    let y' = variant [y] y in
    let pair = make_conjunction (target_at value y,make_equation (make_application (g,x),y))
    and pair' = make_conjunction (target_at value y',make_equation (make_application (g,x'),y')) in
    let stored,image = conjunct_pair (assumption pair) and stored',image' = conjunct_pair (assumption pair') in
    let same = modus_ponens (specialise_list [position;y;y'] stored_unique) (conj stored stored') in
    let images = transitivity image (transitivity same (sym image')) in
    let injective_at = beta_rule (specialise_list [x;x'] (assumption injective)) in
    let equal = modus_ponens (modus_ponens (modus_ponens injective_at satisfied) satisfied') images in
    generalise_list [position;x;x'] (discharge both (choose y first (choose y' second equal))) in
  let graph_admissible = Container.admissible_by source shape graph
      ~domain:[into;onto;assumption covered] ~functional in
  let realised = modus_ponens (specialise_list [shape;graph] Container.generic_certificate.representation) graph_admissible in
  let preimage = make_variable ("preimage",source.value_type) in
  let realises = make_conjunction (make_equation (make_application (source.shape,preimage),shape),
      make_equation (make_application (source.contents,preimage),graph)) in
  let preimage_shape,preimage_contents = conjunct_pair (assumption realises) in
  let preimage_contents = generalise_list [position;x]
      (beta_rule (apply_to_theorem (apply_to_theorem preimage_contents position) x)) in
  let shapes = transitivity (mapped_shape g preimage) preimage_shape in
  let included first second = Container_proof.derive [mapped_contents g preimage;preimage_contents;assumption covered]
      (make_iterated_forall ([position;y],make_implication (target_at first y,target_at second y))) in
  let contents = contents_equal y (mapped g preimage) value included in
  let equal = modus_ponens (specialise_list [mapped g preimage;value] (Container.separating Container.generic_target_certificate))
      (conj shapes contents) in
  let stored = Container_proof.derive [preimage_contents] (stored_satisfy predicate preimage) in
  let image = make_conjunction (make_equation (mapped g preimage,value),stored_satisfy predicate preimage) in
  let lifted = choose preimage (existence realised)
      (exists (make_exists (preimage,image)) preimage (conj equal stored)) in
  generalise_list [predicate;g;value] (discharge injective (discharge covered lifted)))

let lift_on_law = Deferred.defer (fun () -> map_law (Deferred.force lift_on_assuming))

let lift_on container mapping = instantiate_map_law container mapping (Deferred.force lift_on_law)

(* The laws for a function injective everywhere: the restricted laws at the
   predicate that holds of everything, whose premises about it hold
   trivially. *)
let everywhere = make_abstraction (x,truth_term)

let injective_law = Deferred.defer (fun () ->
  let g = source_function "g" in
  let left = make_variable ("left",source.value_type) and right = make_variable ("right",source.value_type) in
  let injective = injectivity g and same = make_equation (mapped g left,mapped g right) in
  let restricted = beta_rule (specialise_list [everywhere;g;left;right] (Deferred.force injective_on_assuming)) in
  map_law (generalise_list [g;left;right] (discharge injective (discharge same
    (Container_proof.derive [restricted;assumption injective;assumption same] (make_equation (left,right)))))))

let injective container mapping = instantiate_map_law container mapping (Deferred.force injective_law)

let lift_law = Deferred.defer (fun () ->
  let g = source_function "g" and value = make_variable ("value",target.value_type) in
  let injective = injectivity g in
  let covered = make_iterated_forall ([position;y],make_implication (target_at value y,
    make_exists (x,make_equation (make_application (g,x),y)))) in
  let restricted = beta_rule (specialise_list [everywhere;g;value] (Deferred.force lift_on_assuming)) in
  let preimage = make_variable ("source",source.value_type) in
  map_law (generalise_list [g;value] (discharge injective (discharge covered
    (Container_proof.derive [restricted;assumption injective;assumption covered]
       (make_exists (preimage,make_equation (mapped g preimage,value))))))))

let lift container mapping = instantiate_map_law container mapping (Deferred.force lift_law)

let related_map_law = Deferred.defer (fun () ->
  let relation = make_variable ("G",make_function_type (source.parameter,make_function_type (target.parameter,prop_type))) in
  let f = source_function "f" and value = make_variable ("value",source.value_type) in
  let respects = make_iterated_forall ([position;x],make_implication (source_at value x,
    make_applications (relation,[x;make_application (f,x)]))) in
  let _,_,stored_unique = Container.admissibility_rules Container.generic_certificate value in
  (* A value stored in the image is the image of the value stored at the same
     position, which the relation relates to it. *)
  let both = make_conjunction (source_at value x,target_at (mapped f value) y) in
  let stored,image = conjunct_pair (assumption both) in
  let preimage,_ = mapped_directions f value in
  let pair = make_conjunction (source_at value x',make_equation (y,make_application (f,x'))) in
  let stored',image_of = conjunct_pair (assumption pair) in
  let same = modus_ponens (specialise_list [position;x;x'] stored_unique) (conj stored stored') in
  let image_of = transitivity image_of (apply_to_term f (sym same)) in
  let related = equality_modus_ponens (apply_to_term (make_application (relation,x)) (sym image_of))
      (modus_ponens (specialise_list [position;x] (assumption respects)) stored) in
  let points = generalise_list [position;x;y] (discharge both
      (choose x' (modus_ponens (specialise_list [position;y] preimage) image) related)) in
  let related = Conversion_proof.by_normal (Container.related_between source target relation value (mapped f value))
      (conj (sym (mapped_shape f value)) points) in
  map_law (generalise_list [relation;f;value] (discharge respects related)))

let related_map container mapping = instantiate_map_law container mapping (Deferred.force related_map_law)

(* A relation from the image of a map relates what it relates through the
   map: [related Q (map f value) other = related (λx z. Q (f x) z) value
   other], with [other] at the third element type; and, with the map on
   the right, [related Q other (map f value) = related (λz x. Q z (f x))
   other value]. The image's shape is the value's and its contents are the
   images of the value's, so only the stored values are reconsidered. *)
let related_map_fusion_law ~right =
  let final = Container.generic_final in
  let f = source_function "f" and value = make_variable ("value",source.value_type) in
  let other = make_variable ("other",final.value_type) and z = make_variable ("z",final.parameter) in
  let relation_type first second = make_function_type (first,make_function_type (second,prop_type)) in
  let between first second relation value other =
    if right then Container.related_between second first relation other value
    else Container.related_between first second relation value other in
  let q = make_variable ("Q",if right then relation_type final.parameter target.parameter
                          else relation_type target.parameter final.parameter) in
  let fused = make_abstractions ((if right then [z;x] else [x;z]),
      make_applications (q,if right then [z;make_application (f,x)] else [make_application (f,x);z])) in
  let lifted = between target final q (mapped f value) other in
  let expected = between source final fused value other in
  let rules = [mapped_shape f value;generalise_list [position;y] (mapped_contents_at f value)] in
  let unfolded = then_conversion (Rewrite.pure_rewrite_conversion rules) beta_normalise_conversion lifted in
  (* Equal images are related alike. *)
  let a = make_variable ("a",target.parameter) in
  let b = variant [a] a in
  let reflexivity = generalise a (reflexive a) in
  let applied image = make_applications (q,if right then [z;image] else [image;z]) in
  let equal = make_equation (a,b) in
  let congruence = beta_rule (apply_to_term (make_abstraction (a,applied a)) (assumption equal)) in
  let moved = equality_modus_ponens (sym congruence) (assumption (applied b)) in
  let transport = generalise_list [a;b;z] (discharge equal (discharge (applied b) moved)) in
  let normal_expected = right_side (conclusion (beta_normalise_conversion expected)) in
  let equivalence = Container_proof.derive_law [reflexivity;transport]
      (make_equation (right_side (conclusion unfolded),normal_expected)) in
  let law = transitivity unfolded (Conversion_proof.by_normal (make_equation (right_side (conclusion unfolded),expected))
      equivalence) in
  generalise_list [final.shape;final.contents] (map_law (generalise_list [q;f;value;other] law))

let related_map_left_law = Deferred.defer (fun () -> related_map_fusion_law ~right:false)
let related_map_right_law = Deferred.defer (fun () -> related_map_fusion_law ~right:true)

let instantiate_fusion container mapping ~final law =
  Container_proof.discharge_premise (specialise mapping.constant
    (Container.instantiate_generic container ~target:mapping.target_parameter ~final law)) mapping.computation

let related_map_left ?final container mapping =
  let final = match final with
    | Some final -> final
    | None -> Container.fresh_element ~avoid:[mapping.target_parameter] ~name:"γ" container in
  instantiate_fusion container mapping ~final (Deferred.force related_map_left_law)

let related_map_right ?final container mapping =
  let final = match final with
    | Some final -> final
    | None -> Container.fresh_element ~avoid:[mapping.target_parameter] ~name:"γ" container in
  instantiate_fusion container mapping ~final (Deferred.force related_map_right_law)

let instantiate substitution map =
  {target_parameter=substitute_types substitution map.target_parameter;constant=Kernel.instantiate substitution map.constant;
   computation=instantiate_type_variables substitution map.computation}
