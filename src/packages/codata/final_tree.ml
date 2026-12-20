[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

type t = {
  paths : Datatype.t;
  root : term;
  step : term;
  subtype : Subtype.t;
  valid : Inductive.t;
  enabled : term;
  root_shape : term;
  root_shape_law : thm;
  out : term;
  out_law : thm;
  coinduct : thm;
  parameter_validity : thm;
}

let shifted path_type step raw position =
  let path = variant (free_variables raw @ free_variables position) (make_variable ("path",path_type)) in
  make_abstraction (path,make_application (raw,make_applications (step,[position;path])))

let well_formed paths root step enabled valid raw shape =
  let position_type,_ = destruct_function_type (type_of step) in
  let shape_type = type_of shape in
  let avoid = free_variables raw @ free_variables shape in
  let position = variant avoid (make_variable ("position",position_type)) in
  let path = variant (position :: avoid) (make_variable ("path",paths.Datatype.ty)) in
  let label = variant (path :: position :: avoid) (make_variable ("label",shape_type)) in
  let active = make_applications (enabled,[shape;position]) in
  make_conjunctions [
    make_equation (make_application (raw,root),make_abstraction (label,make_equation (label,shape)));
    make_forall (position,make_implication (active,make_application (valid,shifted paths.ty step raw position)));
    make_iterated_forall ([position;path;label],make_implication (
      make_applications (raw,[make_applications (step,[position;path]);label]),active))]

let shift tree raw position = shifted tree.paths.ty tree.step raw position
let condition ?valid tree raw shape =
  let valid = Option.value valid ~default:tree.valid.const in
  well_formed tree.paths tree.root tree.step tree.enabled valid raw shape

module Make (D : Datatype.Package) = struct
  let create environment ~name ~parameters container = Environment.transaction environment (fun () ->
    let c = container.Container.presentation in
    let generated role = Generated_name.internal role name in
    let path_parameters = List.map destruct_type_variable (type_variables c.position_type) in
    let paths = Internal_error.head (D.define_types environment
        {Datatype_spec.parameters=path_parameters;
         sorts=[{name=generated "paths";
           constructors=[{name=generated "root";arguments=[]};
                       {name=generated "step";arguments=[Field c.position_type;Rec 0]}]}]}) in
    let root = (Internal_error.head paths.constructors).constant in
    let step = (Internal_error.nth paths.constructors 1).constant in
    let carrier = make_function_type (paths.ty,make_function_type (c.shape_type,prop_type)) in
    let raw = make_variable ("raw",carrier) and shape = make_variable ("shape",c.shape_type) in
    let relation = make_variable ("valid",make_function_type (carrier,prop_type)) in
    let clause = make_iterated_forall ([raw;shape],make_implication (
        well_formed paths root step c.enabled relation raw shape,make_application (relation,raw))) in
    let valid = Inductive.new_coinductive_definition environment (generated "valid") clause in
    let parameter_validity = list_conj (List.map (fun parameter ->
      let variable = make_variable ("parameter",make_type_variable parameter) in generalise variable (reflexive variable)) parameters) in
    let subtype = Environment.declare environment (fun signature -> Subtype.define signature
      {Subtype_spec.name=name;representation=generated "rep";parameters;
       predicate=make_abstraction (raw,make_conjunction (make_application (valid.const,raw),conclusion parameter_validity))}) in
    let condition = well_formed paths root step c.enabled valid.const in
    let existence_goal = make_forall (raw,make_implication (make_application (valid.const,raw),make_exists (shape,condition raw shape))) in
    let existence = Tactics.prove ~bound:(grade valid.cases) existence_goal
        Tactics.(conv_tac beta_normalise_conversion >> Iprover.iprover ~depth:16 [valid.cases]) in
    let other = variant [raw;shape] (make_variable ("other",c.shape_type)) in
    let both = make_conjunction (condition raw shape,condition raw other) in
    let first,second = conjunct_pair (assumption both) in
    let first = Internal_error.head (conj_parts 3 first) and second = Internal_error.head (conj_parts 3 second) in
    let same = beta_rule (apply_to_theorem (transitivity (sym first) second) shape) in
    let equal = equality_modus_ponens same (reflexive shape) in
    let uniqueness = generalise_list [shape;other] (discharge both equal) in
    let value = make_variable ("value",subtype.ty) in
    let raw_value = make_application (subtype.rep,value) in
    let member = left_conjunct (Subtype.member_rep subtype value) in
    let unique = uexists_intro (modus_ponens (specialise raw_value existence) member) (instantiate_theorem [raw_value,to_variable raw] uniqueness) in
    let root_shape_law = Environment.declare environment (fun signature -> new_specification signature
        (Ident.to_string (generated "root_shape")) (Schemas.unique_skolem [value] (generalise value unique))) in
    let root_shape = make_constant (Environment.signature environment) (Ident.to_string (generated "root_shape"),[]) in
    let target = Container.instantiate [subtype.ty,to_type_variable c.parameter] container in
    let position = make_variable ("position",c.position_type) in
    let child = make_variable ("child",subtype.ty) in
    let shape_value = make_application (root_shape,value) in
    let shifted_value = shifted paths.ty step raw_value position in
    let graph = make_abstractions ([position;child],make_conjunction (
      make_applications (c.enabled,[shape_value;position]),
      make_equation (make_application (subtype.rep,child),shifted_value))) in
    let graph_admissible = Container.admissible target.presentation shape_value graph in
    (* A child exists exactly when its position is enabled. Reconstruct this
       from branch validity and the subtype certificate, keeping the possibly
       composite enabling predicate opaque to proof search. *)
    let normal = beta_normalise_conversion graph_admissible in
    let position,properties = destruct_forall (right_side (conclusion normal)) in
    let domain_goal,functional_goal = destruct_conjunction properties in
    let children,enabled = destruct_equation domain_goal in
    let child,child_properties = destruct_exists children in
    let forward = discharge children
        (choose child (assumption children) (left_conjunct (assumption child_properties))) in
    let shifted_value = shifted paths.ty step raw_value position in
    let branches = Internal_error.nth (conj_parts 3 (specialise value root_shape_law)) 1 in
    let valid_child = modus_ponens (beta_rule (specialise position branches)) (assumption enabled) in
    let represented = equality_modus_ponens (beta_rule (Subtype.range_at subtype shifted_value))
        (conj valid_child parameter_validity) in
    let witness,representation = destruct_exists (conclusion represented) in
    let backward = exists children witness (conj (assumption enabled) (assumption representation)) in
    let backward = discharge enabled (choose witness represented backward) in
    let domain = implication_antisymmetry_rule forward backward in
    let variables,body = strip_forall functional_goal in
    let premise,_ = destruct_implication body in
    let left,right = conjunct_pair (assumption premise) in
    let equal = modus_ponens (specialise_list variables (Subtype.unique_rep subtype shifted_value))
        (conj (right_conjunct left) (right_conjunct right)) in
    let functional = generalise_list variables (discharge premise equal) in
    let admissibility = equality_modus_ponens (sym normal) (generalise position (conj domain functional)) in
    let unique_out = modus_ponens (specialise_list [shape_value;graph] target.representation) admissibility in
    let out_name = generated "out" in
    let out_law = Environment.declare environment (fun signature -> new_specification signature
        (Ident.to_string out_name) (Schemas.unique_skolem [value] (generalise value unique_out))) in
    let out = make_constant (Environment.signature environment) (Ident.to_string out_name,[]) in
    let x = make_variable ("x",subtype.ty) and y = make_variable ("y",subtype.ty) in
    let a = make_variable ("a",subtype.ty) and b = make_variable ("b",subtype.ty) in
    let relation = make_variable ("R",make_function_type (subtype.ty,make_function_type (subtype.ty,prop_type))) in
    let related x y = make_applications (relation,[x;y]) in
    let observed x = make_application (out,x) in
    let shape_of x = make_application (target.presentation.shape,observed x) in
    let at x p a = make_applications (target.presentation.contents,[observed x;p;a]) in
    let preservation = make_iterated_forall ([x;y],make_implication (related x y,make_conjunction (
      make_equation (shape_of x,shape_of y),
      make_iterated_forall ([position;a;b],make_implication (make_conjunction (at x position a,at y position b),related a b))))) in
    let represent x = make_application (subtype.rep,x) in
    let path = make_variable ("path",paths.ty) in
    let property path = make_iterated_forall ([x;y],make_implication (related x y,
        make_equation (make_application (represent x,path),make_application (represent y,path)))) in
    let observed_related = beta_rule (modus_ponens (specialise_list [x;y] (assumption preservation)) (assumption (related x y))) in
    let observation_laws value = conjunct_pair (specialise value out_law) in
    let shapes_equal = transitivity (sym (fst (observation_laws x)))
        (transitivity (left_conjunct observed_related) (fst (observation_laws y))) in
    let root_laws value = conj_parts 3 (specialise value root_shape_law) in
    let label = make_variable ("label",c.shape_type) in
    let singleton = make_abstraction (shape,make_abstraction (label,make_equation (label,shape))) in
    let roots_equal = beta_rule (apply_to_term singleton shapes_equal) in
    let initial = transitivity (Internal_error.head (root_laws x))
        (transitivity roots_equal (sym (Internal_error.head (root_laws y)))) in
    let initial = generalise_list [x;y] (discharge (related x y) initial) in
    let next_path = make_applications (step,[position;path]) in
    let parent_at value = make_applications (represent value,[next_path;label]) in
    let active value = right_side (conclusion (beta_normalise_conversion (make_applications (c.enabled,[make_application (root_shape,value);position])))) in
    let active_equal = beta_rule (apply_to_theorem (apply_to_term c.enabled shapes_equal) position) in
    let child_graph value child = make_conjunction (active value,
        make_equation (represent child,shifted paths.ty step (represent value) position)) in
    let domain value = left_conjunct (specialise position (beta_rule (instantiate_theorem [value,to_variable (make_variable ("value",subtype.ty))] admissibility))) in
    let children active_value value = equality_modus_ponens (sym (domain value)) active_value in
    let direction forward =
      let source = if forward then x else y in
      let source_label = assumption (parent_at source) in
      let enabled_source = modus_ponens (specialise_list [position;path;label] (Internal_error.nth (root_laws source) 2)) source_label in
      let enabled_x,enabled_y = if forward then enabled_source,equality_modus_ponens active_equal enabled_source
        else equality_modus_ponens (sym active_equal) enabled_source,enabled_source in
      let gx = assumption (child_graph x a) and gy = assumption (child_graph y b) in
      let contents value child graph =
        let equation = beta_rule (apply_to_theorem (apply_to_theorem (snd (observation_laws value)) position) child) in
        equality_modus_ponens (sym equation) graph in
      let related_children = modus_ponens (specialise_list [position;a;b] (right_conjunct observed_related))
          (conj (contents x a gx) (contents y b gy)) in
      let descendants_equal = modus_ponens (specialise_list [a;b] (assumption (property path))) related_children in
      let at_label = apply_to_theorem descendants_equal label in
      let child_label graph = beta_rule (apply_to_theorem (apply_to_theorem (right_conjunct graph) path) label) in
      let parents_equal = transitivity (sym (child_label gx)) (transitivity at_label (child_label gy)) in
      let target_label = equality_modus_ponens (if forward then parents_equal else sym parents_equal) source_label in
      let target_label = choose a (children enabled_x x) (choose b (children enabled_y y) target_label) in
      discharge (parent_at source) target_label in
    let labels_equal = implication_antisymmetry_rule (direction true) (direction false) in
    let next = Rewrite.pure_rewrite_rule [Schemas.eta_ax] (abstraction_congruence label labels_equal) in
    let next = generalise_list [position;path] (discharge (property path) (generalise_list [x;y] (discharge (related x y) next))) in
    let induction = beta_rule (specialise (make_abstraction (path,property path)) paths.induct) in
    let all_paths = modus_ponens induction (conj initial next) in
    let pointwise = modus_ponens (specialise_list [path;x;y] all_paths) (assumption (related x y)) in
    let raw_equal = Rewrite.pure_rewrite_rule [Schemas.eta_ax] (abstraction_congruence path pointwise) in
    let equal = modus_ponens (specialise_list [x;y] subtype.injective) raw_equal in
    let coinduct = generalise relation (discharge preservation (generalise_list [x;y] (discharge (related x y) equal))) in
    {paths;root;step;subtype;valid;enabled=c.enabled;root_shape;root_shape_law;
     out;out_law;coinduct;parameter_validity})
end
