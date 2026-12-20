open Kernel
open Syntax
open Conversion

type presentation = {
  parameter : simple_type;
  value_type : simple_type;
  shape_type : simple_type;
  position_type : simple_type;
  shape : term;
  contents : term;
  enabled : term;
}
type prepared = { presentation : presentation; admissibility_goal : term; representation_goal : term }
type t = { presentation : presentation; admissibility : thm; representation : thm }

let admissible (presentation : presentation) s graph =
  let avoid = free_variables s @ free_variables graph in
  let p = variant avoid (make_variable ("position",presentation.position_type)) in
  let x = variant (p :: avoid) (make_variable ("x",presentation.parameter)) in
  let y = variant (x :: p :: avoid) (make_variable ("y",presentation.parameter)) in
  let at x = make_applications (graph,[p;x]) in
  make_forall (p,make_conjunction (
    make_iff (make_exists (x,at x),make_applications (presentation.enabled,[s;p])),
    make_iterated_forall ([x;y],make_implication (make_conjunction (at x,at y),make_equation (x,y)))))

let instantiate_presentation substitution p =
  {parameter=substitute_types substitution p.parameter;
   value_type=substitute_types substitution p.value_type;
   shape_type=substitute_types substitution p.shape_type;
   position_type=substitute_types substitution p.position_type;
   shape=instantiate substitution p.shape;contents=instantiate substitution p.contents;
   enabled=instantiate substitution p.enabled}

(* The presentation at another element type. Shapes, positions and enabling
   are independent of the live parameter, so only values and contents change. *)
let at_element (presentation : presentation) element =
  if type_equal element presentation.parameter then presentation
  else instantiate_presentation [element,to_type_variable presentation.parameter] presentation

let related_between (source : presentation) (target : presentation) relation left right =
  let avoid = free_variables relation @ free_variables left @ free_variables right in
  let position = variant avoid (make_variable ("position",source.position_type)) in
  let x = variant (position :: avoid) (make_variable ("x",source.parameter)) in
  let y = variant (x :: position :: avoid) (make_variable ("y",target.parameter)) in
  let at (presentation : presentation) value child = make_applications (presentation.contents,[value;position;child]) in
  make_conjunction (make_equation (make_application (source.shape,left),make_application (target.shape,right)),
    make_iterated_forall ([position;x;y],make_implication (make_conjunction (at source left x,at target right y),make_applications (relation,[x;y]))))

let related (presentation : presentation) relation left right =
  let _,rest = destruct_function_type (type_of relation) in
  let element,_ = destruct_function_type rest in
  related_between presentation (at_element presentation element) relation left right

let member (presentation : presentation) element value =
  let avoid = free_variables element @ free_variables value in
  let position = variant avoid (make_variable ("position",presentation.position_type)) in
  make_exists (position,make_applications (presentation.contents,[value;position;element]))

let every (presentation : presentation) predicate value =
  let avoid = free_variables predicate @ free_variables value in
  let position = variant avoid (make_variable ("position",presentation.position_type)) in
  let x = variant (position :: avoid) (make_variable ("x",presentation.parameter)) in
  make_iterated_forall ([position;x],make_implication (
    make_applications (presentation.contents,[value;position;x]),make_application (predicate,x)))

let admissibility_statement (presentation : presentation) =
  let v = make_variable ("value",presentation.value_type) in
  make_forall (v,admissible presentation (make_application (presentation.shape,v)) (make_application (presentation.contents,v)))

let representation_statement (presentation : presentation) =
  let s = make_variable ("shape",presentation.shape_type) and v = make_variable ("value",presentation.value_type) in
  let graph = make_variable ("graph",make_function_type (presentation.position_type,
      make_function_type (presentation.parameter,prop_type))) in
  make_iterated_forall ([s;graph],make_implication (admissible presentation s graph,
    make_unique_exists (v,make_conjunction (make_equation (make_application (presentation.shape,v),s),
      make_equation (make_application (presentation.contents,v),graph)))))

let prepare signature (presentation : presentation) =
  let {parameter;value_type;shape_type;position_type;shape;contents;enabled} = presentation in
  if not (is_type_variable parameter) then Refusal.refuse "container: the live parameter must be a type variable";
  if List.exists (fun ty -> type_member parameter (type_variables ty)) [shape_type;position_type] then
    Refusal.refuse "container: shapes and positions cannot depend on the live parameter";
  let arrow arguments result = List.fold_right (fun domain range -> make_function_type (domain,range)) arguments result in
  List.iter (fun (name,term,expected) ->
    if not (Signature.admits_term signature term) then Refusal.refuse ("container: foreign " ^ name);
    if free_variables term <> [] then Refusal.refuse ("container: " ^ name ^ " must be closed");
    if not (type_equal (type_of term) expected) then Refusal.refuse ("container: invalid " ^ name ^ " type"))
    ["shape",shape,arrow [value_type] shape_type;
     "contents",contents,arrow [value_type;position_type;parameter] prop_type;
     "enabled",enabled,arrow [shape_type;position_type] prop_type];
  if type_member parameter (term_type_variables enabled) then
    Refusal.refuse "container: enabling cannot depend on the live parameter";
  {presentation;admissibility_goal=admissibility_statement presentation;
   representation_goal=representation_statement presentation}

let obligations prepared = prepared.admissibility_goal,prepared.representation_goal

let certify signature prepared admissibility representation =
  let check operation statement theorem =
    let goal = Tactics.mk_goal ~bound:(grade theorem) statement in
    Proof_state.certify signature goal ~operation theorem in
  let admissibility = check "container admissibility" prepared.admissibility_goal admissibility in
  let representation = check "container representation" prepared.representation_goal representation in
  {presentation=prepared.presentation;admissibility;representation}

let instantiate substitution container =
  {presentation=instantiate_presentation substitution container.presentation;
   admissibility=instantiate_type_variables substitution container.admissibility;
   representation=instantiate_type_variables substitution container.representation}

(* Generic laws are proved once, over opaque operations, and instantiated at
   each certified container. Their proofs never unfold a container's own
   shape, contents or enabling, so their cost does not grow with the layer. *)
let generic_shape_type = make_type_variable "container_shape"
let generic_position_type = make_type_variable "container_position"
let generic_enabled = make_variable ("enabled",make_function_type (generic_shape_type,
    make_function_type (generic_position_type,prop_type)))

let opaque_presentation prefix ~parameter ~value_type =
  {parameter;value_type;shape_type=generic_shape_type;position_type=generic_position_type;
   shape=make_variable (prefix ^ "shape",make_function_type (value_type,generic_shape_type));
   contents=make_variable (prefix ^ "contents",make_function_type (value_type,
       make_function_type (generic_position_type,make_function_type (parameter,prop_type))));
   enabled=generic_enabled}

let generic = opaque_presentation "" ~parameter:(make_type_variable "container_element")
    ~value_type:(make_type_variable "container_value")
let generic_target = opaque_presentation "target_" ~parameter:(make_type_variable "container_target_element")
    ~value_type:(make_type_variable "container_target_value")

let assumed presentation =
  {presentation;admissibility=assumption (admissibility_statement presentation);
   representation=assumption (representation_statement presentation)}

let generic_certificate = assumed generic
let generic_target_certificate = assumed generic_target

(* A third element type, for the composition of relations: its operations
   are opaque like the others', and no law needs its certificates. *)
let generic_final = opaque_presentation "final_" ~parameter:(make_type_variable "container_final_element")
    ~value_type:(make_type_variable "container_final_value")
