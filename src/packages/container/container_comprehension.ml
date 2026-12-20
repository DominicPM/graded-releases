[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

type t = {
  container : Container.t;
  host : Container.t;
  host_map : Container_map.t;
  subtype : Subtype.t;
  erased_subtype : Subtype.t;
  erasing : term;
  erasing_shape : thm;
  shape_law : thm;
  erase : thm;
}

(* Steps between statements that agree up to beta and eta conversion, as
   the host's operations, applied to their arguments, are written unreduced
   in some laws and reduced in others. *)
let chain first second =
  transitivity first (Conversion_proof.by_normal (make_equation (right_side (conclusion first), right_side (conclusion second))) second)

let convert equation theorem = equality_modus_ponens equation (Conversion_proof.by_normal (left_side (conclusion equation)) theorem)

let modus_ponens = Container_proof.discharge_premise

let beta theorem = conversion_rule beta_normalise_conversion theorem

(* The host and its map with the map's target at the unit type. *)
let at_unit_target unit_type (host_map : Container_map.t) =
  let substitution = [ unit_type, to_type_variable host_map.target_parameter ] in
  instantiate substitution host_map.constant, instantiate_type_variables substitution host_map.computation

(* [⊢ ∀value other. shape value = shape other ⇒ map (λx. unit) value = other]:
   the erased value has the other's shape, and its contents, unit at every
   enabled position, are the other's, since unit has one element. *)
let erase ~unit ~unit_unique (host : Container.t) (host_map : Container_map.t) =
  let p = host.presentation in
  let unit_type = type_of unit in
  let erased = Container.instantiate [ unit_type, to_type_variable p.parameter ] host in
  let q = erased.presentation in
  let mapping, computation = at_unit_target unit_type host_map in
  let value = make_variable ("value", p.value_type) and other = make_variable ("other", q.value_type) in
  let constant = make_abstraction (make_variable ("x", p.parameter), unit) in
  let shapes_equal = make_equation (make_application (p.shape, value), make_application (q.shape, other)) in
  let mapped = make_applications (mapping, [ constant; value ]) in
  let computed = specialise_list [ constant; value ] computation in
  let shapes = chain (left_conjunct computed) (assumption shapes_equal) in
  let transported = right_side (conclusion (right_conjunct computed)) in
  let target = make_application (q.contents, other) in
  let position = make_variable ("position", p.position_type) and child = make_variable ("child", unit_type) in
  let at graph = make_applications (graph, [ position; child ]) in
  let source_into, source_onto, _ = Container.admissibility_rules host value in
  let target_into, target_onto, _ = Container.admissibility_rules erased other in
  let enabled = apply_to_theorem (apply_to_term p.enabled (assumption shapes_equal)) position in
  (* Two stored units at one position are the same stored value. *)
  let a = make_variable ("a", unit_type) and b = make_variable ("b", unit_type) in
  let same = chain (specialise a unit_unique) (sym (specialise b unit_unique)) in
  let stored = make_applications (target, [ position; a ]) in
  let moved = convert (apply_to_term (make_application (target, position)) same) (assumption stored) in
  let units = generalise_list [ a; b ] (discharge stored moved) in
  let derive facts goal = Container_proof.derive (List.map beta facts) goal in
  let forward = derive [ source_into; enabled; target_onto; units ]
      (make_implication (at transported, at target)) in
  let backward = derive [ target_into; enabled; source_onto; specialise child unit_unique ]
      (make_implication (at target, at transported)) in
  let pointwise = implication_antisymmetry_rule forward backward in
  let graphs = Conversion_proof.by_normal (make_equation (transported, target))
      (abstraction_congruence position (abstraction_congruence child pointwise)) in
  let contents = chain (right_conjunct computed) graphs in
  let premise, _ = destruct_implication (conclusion (specialise_list [ mapped; other ] (Container.separating erased))) in
  let equal = modus_ponens (specialise_list [ mapped; other ] (Container.separating erased))
      (Conversion_proof.by_normal premise (conj shapes contents)) in
  generalise_list [ value; other ] (discharge shapes_equal equal)

(* [specification] is [⊢ ∃!f. ∀v̄. P f]; declare [f] as [name], keeping any
   type variable of the statement that the constant's type omits through a
   predicate argument, as {!Container_map.define} does, and return the
   constant and its law. *)
let specify environment ~name specification =
  let selected, property = destruct_unique_exists (conclusion specification) in
  let normalize =
    if List.for_all (fun ty -> type_member ty (type_variables (type_of selected))) (term_type_variables property)
    then all_conversion else Rewrite.rewrite_conversion [] in
  let specification = conversion_rule normalize specification in
  let phantom = List.filter (fun ty -> not (type_member ty (type_variables (type_of selected))))
      (term_type_variables (conclusion specification)) in
  let parameters = List.mapi (fun i ty -> make_variable ("index_type_" ^ string_of_int i, make_function_type (ty, prop_type)))
      phantom in
  let witnesses = List.map (fun ty -> make_abstraction (make_variable ("index", ty), truth_term)) phantom in
  let specification = if parameters = [] then specification
    else Schemas.unique_skolem parameters (generalise_list parameters specification) in
  let law = Environment.declare environment (fun signature -> new_specification signature (Ident.to_string name) specification) in
  let constant = make_applications (make_constant (Environment.signature environment) (Ident.to_string name, []), witnesses) in
  let law = specialise_list witnesses law in
  let expected = substitute [ constant, to_variable selected ] property in
  constant, convert (sym (normalize expected)) law

(* The membership [⊢ P c] the comprehension's range law states, from a
   proof of it up to beta conversion. *)
let member_by (subtype : Subtype.t) value theorem =
  Conversion_proof.by_normal (left_side (conclusion (Subtype.range_at subtype value))) theorem

let make environment ~name ~unit ~unit_unique ~(host : Container.t) ~(host_map : Container_map.t) (subtype : Subtype.t)
    ~invariance = Environment.transaction environment (fun () ->
  let p = host.presentation in
  let value_type, represented_type = destruct_function_type (type_of subtype.rep) in
  if not (type_equal represented_type p.value_type) then
    invalid_arg "container: a comprehension container needs a comprehension of the host's value type";
  let unit_type = type_of unit in
  let to_unit = [ unit_type, to_type_variable p.parameter ] in
  let erased_host = Container.instantiate to_unit host in
  let erased_subtype = Subtype.instantiate to_unit subtype in
  let mapping, computation = at_unit_target unit_type host_map in
  let invariance = beta (instantiate_type_variables [ unit_type, to_type_variable host_map.target_parameter ] invariance) in
  let erase = erase ~unit ~unit_unique host host_map in
  let constant = make_abstraction (make_variable ("x", p.parameter), unit) in
  (* The shape: the unique element of the comprehension at unit represented
     by the erased value, which lies in it by invariance. *)
  let value = make_variable ("value", value_type) in
  let represented = make_application (subtype.rep, value) in
  let erased = make_applications (mapping, [ constant; represented ]) in
  let preserved = specialise_list [ constant; represented ] invariance in
  let member = convert (sym preserved)
      (Conversion_proof.by_normal (right_side (conclusion preserved)) (Subtype.member_rep subtype value)) in
  let unique = Subtype.unique_element erased_subtype erased (member_by erased_subtype erased member) in
  let shape, shape_law = specify environment ~name (Schemas.unique_skolem [ value ] (generalise value unique)) in
  let shape_of value = make_application (shape, value) in
  let represent value = make_application (subtype.rep, value) in
  let represent_unit value = make_application (erased_subtype.rep, value) in
  let q = erased_host.presentation in
  let element = make_variable ("value", value_type) and unit_value = make_variable ("shape", erased_subtype.ty) in
  let position = make_variable ("position", p.position_type) in
  let presentation = {
    Container.parameter = p.parameter; value_type; shape_type = erased_subtype.ty; position_type = p.position_type;
    shape;
    contents = make_abstraction (element, make_application (p.contents, represent element));
    enabled = make_abstractions ([ unit_value; position ],
                                 make_applications (p.enabled, [ make_application (q.shape, represent_unit unit_value); position ]));
  } in
  let signature = Environment.signature environment in
  let prepared = Container.prepare signature presentation in
  let admissibility_goal, representation_goal = Container.obligations prepared in
  let erasing = make_application (mapping, constant) in
  let erasing_shape =
    let host_value = make_variable ("value", p.value_type) in
    generalise host_value (left_conjunct (specialise_list [ constant; host_value ] computation)) in
  (* The host shape of a value's shape is the host shape of the value. *)
  let host_shape value =
    chain (apply_to_term q.shape (specialise value shape_law)) (specialise (represent value) erasing_shape) in
  let admissibility =
    let host_admissible = specialise (represent value) host.admissibility in
    let shape = variant [ value ] (make_variable ("shape", p.shape_type)) in
    let at_shape = make_abstraction (shape, Container.admissible p shape (make_application (p.contents, represent value))) in
    let moved = apply_to_term at_shape (host_shape value) in
    let admissible = convert (sym moved) host_admissible in
    Conversion_proof.by_normal admissibility_goal (generalise value admissible) in
  let contents_of value = make_application (presentation.contents, value) in
  (* Equal shapes and contents determine the host representation, and so
     the element. *)
  let separating =
    let left = make_variable ("left", value_type) and right = make_variable ("right", value_type) in
    let both = make_conjunction (make_equation (shape_of left, shape_of right),
                                 make_equation (contents_of left, contents_of right)) in
    let shapes, contents = conjunct_pair (assumption both) in
    let host_shapes = chain (sym (host_shape left))
        (chain (apply_to_term q.shape (apply_to_term erased_subtype.rep shapes)) (host_shape right)) in
    let host_contents = beta contents in
    let separating = specialise_list [ represent left; represent right ] (Container.separating host) in
    let premise, _ = destruct_implication (conclusion separating) in
    let represented = modus_ponens separating (Conversion_proof.by_normal premise (conj host_shapes host_contents)) in
    let equal = convert (specialise_list [ left; right ] (Subtype.rep_inj_eq subtype)) represented in
    generalise_list [ left; right ] (discharge both equal) in
  (* An admissible graph at a shape is the host's at its host shape; the
     host value realising it lies in the comprehension, since its erasure
     is the shape's representation. *)
  let existence =
    let shape_variable = make_variable ("shape", erased_subtype.ty) in
    let graph = make_variable ("graph", make_function_type (p.position_type, make_function_type (p.parameter, prop_type))) in
    let condition = Container.admissible presentation shape_variable graph in
    let host_shape_of = make_application (q.shape, represent_unit shape_variable) in
    let host_condition = Conversion_proof.by_normal (Container.admissible p host_shape_of graph) (assumption condition) in
    let realised = Logic.existence (modus_ponens (specialise_list [ host_shape_of; graph ] host.representation) host_condition) in
    let witness, property = destruct_exists (conclusion realised) in
    let host_value = variant (free_variables (conclusion realised) @ [ value ]) (make_variable ("realised", p.value_type)) in
    let property = substitute [ host_value, to_variable witness ] property in
    let shaped, stored = conjunct_pair (assumption property) in
    let erasure = modus_ponens (specialise_list [ host_value; represent_unit shape_variable ] erase) shaped in
    let erased_member = Rewrite.pure_rewrite_rule [ sym erasure ] (Subtype.member_rep erased_subtype shape_variable) in
    let preserved = specialise_list [ constant; host_value ] invariance in
    let in_comprehension = convert preserved
        (Conversion_proof.by_normal (left_side (conclusion preserved)) erased_member) in
    let element = Logic.existence (Subtype.unique_element subtype host_value (member_by subtype host_value in_comprehension)) in
    let chosen, chosen_property = destruct_exists (conclusion element) in
    let chosen_value = variant (host_value :: free_variables (conclusion element)) (make_variable ("element", value_type)) in
    let represents = assumption (substitute [ chosen_value, to_variable chosen ] chosen_property) in
    let shape_equal =
      let law = specialise chosen_value shape_law in
      let erased_chosen = apply_to_term (make_application (mapping, constant)) represents in
      let unit_equal = chain law (chain erased_chosen erasure) in
      convert (specialise_list [ shape_of chosen_value; shape_variable ] (Subtype.rep_inj_eq erased_subtype))
        unit_equal in
    let contents_equal = Conversion_proof.by_normal (make_equation (contents_of chosen_value, graph))
        (chain (apply_to_term p.contents represents) stored) in
    let body = make_conjunction (make_equation (shape_of chosen_value, shape_variable),
                                 make_equation (contents_of chosen_value, graph)) in
    let found = Logic.exists (make_exists (chosen_value, body)) chosen_value (conj shape_equal contents_equal) in
    let found = Logic.choose host_value realised (Logic.choose chosen_value element found) in
    generalise_list [ shape_variable; graph ] (discharge condition found) in
  let representation = Conversion_proof.by_normal representation_goal
      (Container.representation_from_existence presentation ~existence ~separating) in
  let container = Container.certify (Environment.signature environment) prepared admissibility representation in
  { container; host; host_map; subtype; erased_subtype; erasing; erasing_shape; shape_law; erase })

(* [⊢ hs (rep left) = hs (rep right) ⇒ rep (shape left) = rep (shape right)]
   in its parts: the erasures of two host values of one shape agree. *)
let same_erasure (c : t) left right shapes =
  let erasure value = specialise value c.erasing_shape in
  let agreed = modus_ponens (specialise_list [ right; make_application (c.erasing, left) ] c.erase)
      (chain (sym shapes) (sym (erasure left))) in
  sym agreed

let map_computation (c : t) ~mapping ~law =
  let p = c.host.presentation in
  let target = c.host_map.target_parameter in
  let to_target = [ target, to_type_variable p.parameter ] in
  let value_type, _ = destruct_function_type (type_of c.subtype.rep) in
  let f = make_variable ("f", make_function_type (p.parameter, target)) in
  let value = make_variable ("value", value_type) in
  let mapped = make_applications (mapping, [ f; value ]) in
  let represented = make_application (c.subtype.rep, value) in
  let image = make_applications (c.host_map.constant, [ f; represented ]) in
  let moved = Conversion_proof.by_normal (make_equation (make_application (instantiate to_target c.subtype.rep, mapped), image))
      (specialise_list [ f; value ] law) in
  let computed = specialise_list [ f; represented ] c.host_map.computation in
  (* Both shapes are represented by one erased value. *)
  let image_law = specialise mapped (instantiate_type_variables to_target c.shape_law) in
  let erasing_at_target = operator (right_side (conclusion image_law)) in
  let image_law = chain image_law (apply_to_term erasing_at_target moved) in
  let erase_at_target = instantiate_type_variables to_target c.erase in
  let erased = modus_ponens (specialise_list [ image; make_application (c.erasing, represented) ] erase_at_target)
      (chain (left_conjunct computed) (sym (specialise represented c.erasing_shape))) in
  let representations = chain image_law (chain erased (sym (specialise value c.shape_law))) in
  let shape_of = c.container.presentation.shape in
  let shape = convert
      (specialise_list [ make_application (instantiate to_target shape_of, mapped); make_application (shape_of, value) ]
         (Subtype.rep_inj_eq c.erased_subtype)) representations in
  let contents = chain (apply_to_term (instantiate to_target p.contents) moved) (right_conjunct computed) in
  generalise_list [ f; value ] (conj shape contents)

let related_preserves (c : t) =
  let p = c.host.presentation and presentation = c.container.presentation in
  let relation = make_variable ("R", make_function_type (p.parameter, make_function_type (p.parameter, prop_type))) in
  let left = make_variable ("left", presentation.value_type) and right = make_variable ("right", presentation.value_type) in
  let represent value = make_application (c.subtype.rep, value) in
  let related = Container.related p relation (represent left) (represent right) in
  let shapes, points = conjunct_pair (assumption related) in
  let erasures = same_erasure c (represent left) (represent right) shapes in
  let representations = chain (specialise left c.shape_law)
      (chain erasures (sym (specialise right c.shape_law))) in
  let shape_of value = make_application (presentation.shape, value) in
  let shape = convert
      (specialise_list [ shape_of left; shape_of right ] (Subtype.rep_inj_eq c.erased_subtype)) representations in
  let lifted = Conversion_proof.by_normal (Container.related presentation relation left right) (conj shape points) in
  generalise_list [ relation; left; right ] (discharge related lifted)

let invariance (subtype : Subtype.t) ~map =
  let functions, rest = destruct_function_type (type_of map) in
  let parameter, target = destruct_function_type functions in
  let value_type, _ = destruct_function_type rest in
  let f = make_variable ("f", functions) and value = make_variable ("value", value_type) in
  let holds subtype argument = left_side (conclusion (Subtype.range_at subtype argument)) in
  let mapped = make_applications (map, [ f; value ]) in
  let at_target = Subtype.instantiate [ target, to_type_variable parameter ] subtype in
  let statement = make_iterated_forall ([ f; value ], make_equation (holds at_target mapped, holds subtype value)) in
  right_side (conclusion (beta_normalise_conversion statement))
