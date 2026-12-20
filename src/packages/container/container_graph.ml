[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

let graph_type ty =
  let position,rest = destruct_function_type ty in
  let element,result = destruct_function_type rest in
  if not (type_equal result prop_type) then invalid_arg "container graph: contents must be propositional";
  position,element

let graph_types graph = graph_type (type_of graph)

let reindex f graph =
  let position_type,_ = graph_types graph in
  let source,target = destruct_function_type (type_of f) in
  if not (type_equal target position_type) then invalid_arg "container graph: the index map has the wrong target type";
  let position = variant (free_variables f @ free_variables graph) (make_variable ("position",source)) in
  make_abstraction (position,make_application (graph,make_application (f,position)))

let transport f graph =
  let position_type,element = graph_types graph in
  let source,target = destruct_function_type (type_of f) in
  if not (type_equal source element) then invalid_arg "container graph: the map has the wrong source type";
  let avoid = free_variables f @ free_variables graph in
  let position = variant avoid (make_variable ("position",position_type)) in
  let child = variant (position :: avoid) (make_variable ("child",target)) in
  let witness = variant (position :: child :: avoid) (make_variable ("source",source)) in
  make_abstractions ([position;child],make_exists (witness,make_conjunction (
      make_applications (graph,[position;witness]),make_equation (child,make_application (f,witness)))))

let extensionality position element point =
  Rewrite.pure_rewrite_rule [Schemas.eta_ax] (abstraction_congruence position (abstraction_congruence element point))

let reindex_transport index_map f graph =
  let left = reindex index_map (transport f graph) in
  let right = transport f (reindex index_map graph) in
  let normalize = Conversion_proof.beta_eta in
  transitivity (normalize left) (sym (normalize right))

let position_type = make_type_variable "graph_position"
let source_type = make_type_variable "graph_source"
let intermediate_type = make_type_variable "graph_intermediate"
let target_type = make_type_variable "graph_target"

let graph = make_variable ("graph",make_function_type (position_type,make_function_type (source_type,prop_type)))
let source = make_variable ("source",source_type)
let f = make_variable ("f",make_function_type (source_type,intermediate_type))
let g = make_variable ("g",make_function_type (intermediate_type,target_type))

let identity_rule =
  let goal = make_equation (transport (make_abstraction (source,source)) graph,graph) in
  let proof = Tactics.prove ~bound:World.intuitionistic goal Tactics.(
    fun_ext_tac >> gen_tac >> fun_ext_tac >> gen_tac >> beta_tac >>
    conv_tac (top_depth_conversion Quantifier_conversion.exists_leaf_conversion) >> refl_tac) in
  generalise graph proof

let composition_rule =
  let composite = make_abstraction (source,make_application (g,make_application (f,source))) in
  let goal = make_equation (transport g (transport f graph),transport composite graph) in
  let proof = Tactics.prove ~bound:World.intuitionistic goal Tactics.(
    fun_ext_tac >> gen_tac >> fun_ext_tac >> gen_tac >> beta_tac >> Iprover.iprover ~depth:4 []) in
  generalise_list [graph;f;g] proof

let identity graph =
  let positions,element = graph_types graph in
  let theorem = instantiate_type_variables [positions,to_type_variable position_type;element,to_type_variable source_type] identity_rule in
  beta_rule (specialise graph theorem)

let composition f g graph =
  let positions,element = graph_types graph in
  let domain,intermediate = destruct_function_type (type_of f) in
  let next,target = destruct_function_type (type_of g) in
  if not (type_equal element domain && type_equal intermediate next) then
    invalid_arg "container graph: the two maps do not compose";
  let theorem = instantiate_type_variables [positions,to_type_variable position_type;element,to_type_variable source_type;
      intermediate,to_type_variable intermediate_type;target,to_type_variable target_type] composition_rule in
  beta_rule (specialise_list [graph;f;g] theorem)

let bind outer inner =
  let outer_position,value_type = graph_types outer in
  let value,range = destruct_function_type (type_of inner) in
  let inner_position,element = graph_type range in
  if not (type_equal value value_type) then invalid_arg "container graph: inner values have the wrong type";
  let avoid = free_variables outer @ free_variables inner in
  let p = variant avoid (make_variable ("outer_position",outer_position)) in
  let q = variant (p :: avoid) (make_variable ("inner_position",inner_position)) in
  let child = variant (p :: q :: avoid) (make_variable ("child",element)) in
  let value = variant (p :: q :: child :: avoid) (make_variable ("value",value_type)) in
  make_abstractions ([p;q;child],make_exists (value,make_conjunction (
    make_applications (outer,[p;value]),make_applications (inner,[value;q;child]))))

let inner_position_type = make_type_variable "graph_inner_position"
let value_type = make_type_variable "graph_value"

let outer_transport_rule =
  let outer = make_variable ("outer",make_function_type (position_type,make_function_type (source_type,prop_type))) in
  let inner = make_variable ("inner",make_function_type (intermediate_type,make_function_type (inner_position_type,make_function_type (target_type,prop_type)))) in
  let mapped_inner = make_abstraction (source,make_application (inner,make_application (f,source))) in
  let goal = make_equation (bind (transport f outer) inner,bind outer mapped_inner) in
  let proof = Tactics.prove ~bound:World.intuitionistic goal Tactics.(
    fun_ext_tac >> gen_tac >> fun_ext_tac >> gen_tac >> fun_ext_tac >> gen_tac >>
    beta_tac >> Iprover.iprover ~depth:4 []) in
  generalise_list [outer;inner;f] proof

let inner_transport_rule =
  let outer = make_variable ("outer",make_function_type (position_type,make_function_type (value_type,prop_type))) in
  let inner = make_variable ("inner",make_function_type (value_type,make_function_type (inner_position_type,make_function_type (source_type,prop_type)))) in
  let f = make_variable ("f",make_function_type (source_type,target_type)) in
  let value = make_variable ("value",value_type) and position = make_variable ("position",position_type) in
  let mapped_inner = make_abstraction (value,transport f (make_application (inner,value))) in
  let mapped_outer = make_abstraction (position,transport f (make_application (bind outer inner,position))) in
  let goal = make_equation (bind outer mapped_inner,mapped_outer) in
  let proof = Tactics.prove ~bound:World.intuitionistic goal Tactics.(
    fun_ext_tac >> gen_tac >> fun_ext_tac >> gen_tac >> fun_ext_tac >> gen_tac >>
    beta_tac >> Iprover.iprover ~depth:4 []) in
  generalise_list [outer;inner;f] proof

let transport_outer f outer inner =
  let positions,element = graph_types outer in
  let source,target = destruct_function_type (type_of f) in
  let value,range = destruct_function_type (type_of inner) in
  let inner_positions,result = graph_type range in
  if not (type_equal source element && type_equal target value) then
    invalid_arg "container graph: the outer transport has incompatible types";
  let theorem = instantiate_type_variables [positions,to_type_variable position_type;inner_positions,to_type_variable inner_position_type;
      source,to_type_variable source_type;target,to_type_variable intermediate_type;result,to_type_variable target_type] outer_transport_rule in
  beta_rule (specialise_list [outer;inner;f] theorem)

let transport_inner f outer inner =
  let positions,element = graph_types outer in
  let value,range = destruct_function_type (type_of inner) in
  let inner_positions,source = graph_type range in
  let domain,target = destruct_function_type (type_of f) in
  if not (type_equal element value && type_equal domain source) then
    invalid_arg "container graph: the inner transport has incompatible types";
  let theorem = instantiate_type_variables [positions,to_type_variable position_type;inner_positions,to_type_variable inner_position_type;
      value,to_type_variable value_type;source,to_type_variable source_type;target,to_type_variable target_type] inner_transport_rule in
  beta_rule (specialise_list [outer;inner;f] theorem)

let congruent_transport_rule =
  let left = make_variable ("left",make_function_type (position_type,make_function_type (source_type,prop_type)))
  and right = make_variable ("right",make_function_type (position_type,make_function_type (intermediate_type,prop_type))) in
  let f = make_variable ("f",make_function_type (source_type,target_type))
  and g = make_variable ("g",make_function_type (intermediate_type,target_type)) in
  let p = make_variable ("position",position_type) and x = make_variable ("x",source_type)
  and y = make_variable ("y",intermediate_type) in
  let at graph value = make_applications (graph,[p;value]) in
  let domains = make_forall (p,make_iff (make_exists (x,at left x),make_exists (y,at right y))) in
  let matching = make_iterated_forall ([p;x;y],make_implication (make_conjunction (at left x,at right y),
      make_equation (make_application (f,x),make_application (g,y)))) in
  let goal = make_implication (domains,make_implication (matching,make_equation (transport f left,transport g right))) in
  let proof = Tactics.prove ~bound:World.intuitionistic goal Tactics.(
    repeat disch_tac >> fun_ext_tac >> gen_tac >> fun_ext_tac >> gen_tac >>
    beta_tac >> Iprover.iprover ~depth:5 []) in
  generalise_list [left;right;f;g] proof

let congruent_transport f left g right =
  let positions,source = graph_types left and other_positions,intermediate = graph_types right in
  let domain,target = destruct_function_type (type_of f) and other_domain,other_target = destruct_function_type (type_of g) in
  if not (type_equal positions other_positions && type_equal source domain
      && type_equal intermediate other_domain && type_equal target other_target) then
    invalid_arg "container graph: congruent transport has incompatible types";
  let theorem = instantiate_type_variables [positions,to_type_variable position_type;source,to_type_variable source_type;
      intermediate,to_type_variable intermediate_type;target,to_type_variable target_type] congruent_transport_rule in
  beta_rule (specialise_list [left;right;f;g] theorem)
