[@@@warning "+4"]

open Kernel
open Syntax
open Conversion

type erasure = {
  source : Datatype.t;
  target : Datatype.t;
  parameter : simple_type;
  constant : term;
  equations : thm;
}

type positions = {
  slot_type : Datatype.t;
  paths : Datatype.t;
  slots : term option list list;
  here : term;
  descend : term;
  into : term option list list;
  within : term option list list;
}

type field = {
  container : Container.t;
  mapping : Container_map.t;
  lifting : term;
  preserves : thm;
  relation : target:simple_type -> (term * thm,string) result;
}

(* A field holding the live parameter inside another type, with its
   container [erased] at the shapes' singleton type, its erasure [erase],
   the field's map of the constant function onto the singleton, the
   singleton's law [unit_unique], [⊢ ∀x. x = unit], and the laws that read
   its erased value's contents ([reading], [⊢ ∀u i. (∃x. contents (erase
   u) i x) = (∃y. contents u i y)]) and that a position of the field stores
   one value ([functional]), beta-normal. *)
type contained = {
  field : field;
  erased : Container.t;
  erase : term;
  unit_unique : thm;
  reading : thm;
  functional : thm;
}

type prepared = {
  erasure : erasure;
  positions : positions;
  presentation : Container.presentation;
  obligations : Container.prepared;
  equations : thm list;
  contained : contained option list list;
}

type relator = { constant : term; equations : thm list }

let define_fold ?(parameters=[]) environment ~name (datatype : Datatype.t) ~result_type make_case =
  let cases = List.mapi (fun i (constructor : Datatype.constructor) ->
    let arguments = List.mapi (fun j kind ->
      make_variable ((match kind with Datatype.Field _ -> "argument" | Rec | Nested _ -> "recursive") ^ string_of_int j,
                     Datatype.argument_type datatype.ty kind)) constructor.arguments in
    let recursive_results = List.filter_map (fun (j,kind) -> match kind with
      | Datatype.Rec | Nested _ -> Some (make_variable ("result" ^ string_of_int j,Datatype.argument_type result_type kind))
      | Field _ -> None) (List.mapi (fun j kind -> j,kind) constructor.arguments) in
    make_abstractions (arguments @ recursive_results,make_case i arguments recursive_results)) datatype.constructors in
  Datatype_fold.define ~parameters environment ~name datatype ~result_type ~cases

(* A nested argument's container at the datatype, with the laws that read
   the content and enabling graphs of a value stored in it back to that
   value: [every] is its universal predicate's law, [readings] state
   [∀u i rest element. (∃g. contents (map contents u) i g ∧ g rest element)
   = (∃t. contents u i t ∧ contents t rest element)] and its analogue for
   the enabled paths of the erased value, and [functional] that a position
   of [u] stores one value. [shape_every] and [shape_reading] are the
   universal predicate's law and the enabled paths' reading for a nested
   argument of a shape. All are beta-normal, as the goals they rewrite
   are. [opaque] are the container's contents at the datatype and at its
   shapes where they unfold to an existential over intermediate values, as
   a composite's do, which a search takes as opaque relations
   ({!Container_proof.derive}). *)
type nested_laws = {
  nesting : Datatype_registry.nesting;
  container : Container.t;
  every : thm;
  shape_every : thm;
  shape_reading : thm;
  readings : thm list;
  functional : thm;
  opaque : term list;
}

let normal = conversion_rule beta_normalise_conversion

(* [⊢ ∀u i g. contents image i g = (∃t. contents u i t ∧ g = h t)] from
   [image], a law [⊢ image = mapping h u] about the variable [u]. *)
let stored_graph (nesting : Datatype_registry.nesting) ~u ~i h image =
  let g = make_variable ("g",snd (destruct_function_type (type_of h))) in
  let law = Logic.specialise_matching_list [h;u;i;g] nesting.contents_map in
  let applied,_ = destruct_application (left_side (conclusion law)) in
  let applied,_ = destruct_application applied in
  let contents,_ = destruct_application applied in
  let image_law = apply_to_theorem (apply_to_theorem (apply_to_term contents image) i) g in
  normal (Logic.generalise_list [u;i;g] (transitivity image_law law))

(* [⊢ map h value = mapping h value], with its left side beta-normal. *)
let public_map (nesting : Datatype_registry.nesting) h value =
  normal (Logic.specialise_matching_list [h;value] nesting.map_law)

let nested_laws prepared =
  let c = prepared.presentation in
  let nestings = List.concat_map (fun (constructor : Datatype.constructor) ->
    List.filter_map (function Datatype.Nested nesting -> Some nesting | Field _ | Rec -> None)
      constructor.arguments) prepared.erasure.source.constructors in
  let rest = make_variable ("rest",prepared.positions.paths.ty) and element = make_variable ("element",c.parameter) in
  List.map (fun (nesting : Datatype_registry.nesting) ->
    let source = [c.value_type,to_type_variable nesting.hole] in
    let f = Container.instantiate source nesting.container in
    let u = make_variable ("u",f.presentation.value_type) in
    let i = make_variable ("i",f.presentation.position_type) in
    let t = make_variable ("t",c.value_type) in
    let reading ?(container=f) ?(u=u) ?(t=t) ~arguments h image =
      let graph = stored_graph nesting ~u ~i h image in
      let g = Internal_error.nth (fst (strip_forall (conclusion graph))) 2 in
      let stored = left_side (snd (strip_forall (conclusion graph))) in
      let goal = make_iterated_forall (u :: i :: arguments,make_equation (
        make_exists (g,make_conjunction (stored,make_applications (g,arguments))),
        make_exists (t,make_conjunction (make_applications (container.Container.presentation.contents,[u;i;t]),
          make_applications (h,t :: arguments))))) in
      normal (Container_proof.derive_law [graph] goal) in
    let contents_reading = reading ~arguments:[rest;element] c.contents (public_map nesting c.contents u) in
    let x = make_variable ("x",c.value_type) in
    let enabled = make_abstraction (x,make_application (c.enabled,make_application (c.shape,x))) in
    let composition = normal (Logic.specialise_matching_list [c.shape;c.enabled;u] nesting.composition) in
    let enabled_reading = reading ~arguments:[rest] enabled (transitivity composition (public_map nesting enabled u)) in
    let _,_,functional = Container.admissibility_rules f u in
    let at_shape = [c.shape_type,to_type_variable nesting.hole] in
    let g = Container.instantiate at_shape nesting.container in
    let s = make_variable ("s",g.presentation.value_type) and sigma = make_variable ("σ",c.shape_type) in
    let shape_reading = reading ~container:g ~u:s ~t:sigma ~arguments:[rest] c.enabled (public_map nesting c.enabled s) in
    {nesting;container=f;
     every=instantiate_type_variables source nesting.every_law;
     shape_every=instantiate_type_variables at_shape nesting.every_law;
     shape_reading;
     readings=[contents_reading;enabled_reading];
     functional=Logic.generalise u functional;
     opaque=List.filter (fun contents -> is_exists (snd (strip_abstractions contents)))
         [f.presentation.contents;g.presentation.contents]}) nestings

let nested_readings prepared = List.map (fun laws -> Internal_error.head laws.readings) (nested_laws prepared)

(* {2 Fields holding the live parameter inside other types}

   A field of a type such as [list α] holds the live parameter in a
   container of its own. Its positions are paths of the datatype's
   container, ending there; its erasure is its map of the constant function
   onto the singleton, so that its container's positions survive in the
   shape while its values do not. *)

(* The field's map at the singleton type of [unit], of the constant
   function onto it. *)
let erasing ~unit (field : field) =
  let f = field.container.presentation in
  let map = instantiate [type_of unit,to_type_variable field.mapping.target_parameter] field.mapping.constant in
  make_application (map,make_abstraction (make_variable ("x",f.parameter),unit))

let singleton (laws : contained) = right_side (snd (strip_forall (conclusion laws.unit_unique)))

(* The field's container at the element type [element], with its erasure
   there, its map's computation law and its contents law
   ({!Container_map.contents_map}), both at the singleton target. *)
let contained_at (laws : contained) element =
  let fp = laws.field.container.presentation in
  let substitution = [element,to_type_variable fp.parameter] in
  let at_unit = substitution @ [type_of (singleton laws),to_type_variable laws.field.mapping.target_parameter] in
  Container.instantiate substitution laws.field.container,instantiate substitution laws.erase,
  instantiate_type_variables at_unit laws.field.mapping.computation,
  instantiate_type_variables at_unit (Container_map.contents_map laws.field.container laws.field.mapping)

(* [⊢ shape (erase value) = shape value]: an erasure keeps its shape. *)
let erased_shape erase computation value =
  let _,constant = destruct_application erase in
  Logic.left_conjunct (Logic.specialise_list [constant;value] computation)

let contained ~unit_unique (field : field) =
  let unit = right_side (snd (strip_forall (conclusion unit_unique))) in
  let unit_type = type_of unit in
  let f = field.container in
  let fp = f.presentation in
  let erased = Container.instantiate [unit_type,to_type_variable fp.parameter] f in
  let erase = erasing ~unit field in
  let u = make_variable ("u",fp.value_type) and i = make_variable ("i",fp.position_type) in
  let x = make_variable ("x",unit_type) and y = make_variable ("y",fp.parameter) in
  let contents_map = instantiate_type_variables [unit_type,to_type_variable field.mapping.target_parameter]
      (Container_map.contents_map f field.mapping) in
  let goal = make_iterated_forall ([u;i],make_equation (
    make_exists (x,make_applications (erased.presentation.contents,[make_application (erase,u);i;x])),
    make_exists (y,make_applications (fp.contents,[u;i;y])))) in
  let reading = normal (Container_proof.derive_law [contents_map;reflexive unit] goal) in
  let _,_,functional = Container.admissibility_rules f u in
  {field;erased;erase;unit_unique;reading;functional=normal (Logic.generalise u functional)}

let all_contained prepared = List.concat_map (List.filter_map Fun.id) prepared.contained

let contained_argument prepared i j = Internal_error.nth (Internal_error.nth prepared.contained i) j

(* [⊢ ∀u u'. erase u = erase u' ⇒ (∀i x. contents u i x = contents u' i x)
   ⇒ u = u']: fields of equal erasures and equal contents are equal, by
   the separation of the field's container, since an erasure keeps its
   shape. *)
let contained_separation (laws : contained) =
  let f = laws.field.container and gp = laws.erased.presentation in
  let fp = f.presentation in
  let _,erase,computation,_ = contained_at laws fp.parameter in
  let u = make_variable ("u",fp.value_type) and u' = make_variable ("u'",fp.value_type) in
  let i = make_variable ("i",fp.position_type) and x = make_variable ("x",fp.parameter) in
  let erased value = make_application (erase,value) in
  let equal = make_equation (erased u,erased u') in
  let agree = make_iterated_forall ([i;x],make_equation (make_applications (fp.contents,[u;i;x]),
    make_applications (fp.contents,[u';i;x]))) in
  let shapes = transitivity (sym (erased_shape erase computation u))
      (transitivity (apply_to_term gp.shape (assumption equal)) (erased_shape erase computation u')) in
  let pointwise = abstraction_congruence i (abstraction_congruence x (Logic.specialise_list [i;x] (assumption agree))) in
  let contents = Conversion_proof.by_conversion Conversion_proof.beta_eta
      (make_equation (make_application (fp.contents,u),make_application (fp.contents,u'))) pointwise in
  let separated = Logic.modus_ponens (Logic.specialise_list [u;u'] (Container.separating f)) (Logic.conj shapes contents) in
  Logic.generalise_list [u;u'] (Logic.discharge equal (Logic.discharge agree separated))

(* [⊢ ∀i x x'. contents s i x' ⇒ contents s i x] at the singleton type:
   an erased field stores the singleton wherever it stores anything. *)
let singleton_contents (laws : contained) s =
  let gp = laws.erased.presentation in
  let i = make_variable ("i",gp.position_type) in
  let x = make_variable ("x",gp.parameter) and x' = make_variable ("x'",gp.parameter) in
  let stored = make_applications (gp.contents,[s;i;x']) in
  let equal = transitivity (Logic.specialise x' laws.unit_unique) (sym (Logic.specialise x laws.unit_unique)) in
  let moved = equality_modus_ponens (apply_to_term (make_applications (gp.contents,[s;i])) equal) (assumption stored) in
  Logic.generalise_list [i;x;x'] (Logic.discharge stored moved)

(* [⊢ ∀s graph. (∀i. ((∃y. graph i y) = (∃x. contents s i x)) ∧ (∀y y'.
   graph i y ∧ graph i y' ⇒ y = y')) ⇒ ∃u. erase u = s ∧ (∀i y. contents u
   i y = graph i y)], beta-normal: a graph admissible at the positions of
   an erased field is realised by a field of that erasure, the field
   container's unique realisation; no value is chosen. *)
let contained_existence (laws : contained) =
  let f = laws.field.container and g = laws.erased in
  let fp = f.presentation and gp = g.presentation in
  let _,erase,computation,contents_map = contained_at laws fp.parameter in
  let s = make_variable ("s",gp.value_type) in
  let graph = make_variable ("graph",make_function_type (fp.position_type,make_function_type (fp.parameter,prop_type))) in
  let i = make_variable ("i",fp.position_type) and x = make_variable ("x",gp.parameter) in
  let y = make_variable ("y",fp.parameter) and y' = make_variable ("y'",fp.parameter) in
  let at i y = make_applications (graph,[i;y]) in
  let single = make_iterated_forall ([y;y'],make_implication (make_conjunction (at i y,at i y'),make_equation (y,y'))) in
  let hypothesis = make_forall (i,make_conjunction (
    make_equation (make_exists (y,at i y),make_exists (x,make_applications (gp.contents,[s;i;x]))),single)) in
  let into_s,onto_s,_ = Container.admissibility_rules g s in
  let functional = Container_proof.derive [assumption hypothesis] (make_forall (i,single)) in
  let shape = make_application (gp.shape,s) in
  let admissible = Container.admissible_by fp shape graph ~domain:[into_s;onto_s;assumption hypothesis] ~functional in
  let realisation = Logic.existence (Container_proof.discharge_premise
      (Logic.specialise_list [shape;graph] f.representation) admissible) in
  let u = make_variable ("u",fp.value_type) in
  let realises = make_conjunction (make_equation (make_application (fp.shape,u),shape),
    make_equation (make_application (fp.contents,u),graph)) in
  let shape_law,contents_law = Logic.conjunct_pair (assumption realises) in
  let pointwise = normal (Logic.generalise_list [i;y] (apply_to_theorem (apply_to_theorem contents_law i) y)) in
  let shapes = transitivity (erased_shape erase computation u) shape_law in
  let point = Container_proof.derive_law [contents_map;pointwise;assumption hypothesis;laws.unit_unique;singleton_contents laws s]
      (make_iterated_forall ([i;x],make_equation (make_applications (gp.contents,[make_application (erase,u);i;x]),
        make_applications (gp.contents,[s;i;x])))) in
  let contents = Conversion_proof.by_conversion Conversion_proof.beta_eta
      (make_equation (make_application (gp.contents,make_application (erase,u)),make_application (gp.contents,s)))
      (abstraction_congruence i (abstraction_congruence x (Logic.specialise_list [i;x] point))) in
  let erasure = Logic.modus_ponens (Logic.specialise_list [make_application (erase,u);s] (Container.separating g))
      (Logic.conj shapes contents) in
  let property u = make_conjunction (make_equation (make_application (erase,u),s),
    make_iterated_forall ([i;y],make_equation (make_applications (fp.contents,[u;i;y]),at i y))) in
  let target = make_exists (u,property u) in
  let witnessed = Logic.exists target u (Conversion_proof.by_conversion Conversion_proof.beta_eta (property u)
      (Logic.conj erasure pointwise)) in
  normal (Logic.generalise_list [s;graph] (Logic.discharge hypothesis (Logic.choose u realisation witnessed)))

(* [⊢ ∀a b. (erase a = erase b) = (shape a = shape b)], for [b] a field
   at the element type [target]: an erasure keeps exactly the shape, since
   the positions at which it stores the singleton are those enabled in it. *)
let contained_shapes (laws : contained) ~target =
  let f = laws.field.container and g = laws.erased in
  let fp = f.presentation and gp = g.presentation in
  let _,erase,computation,contents_map = contained_at laws fp.parameter in
  let f',erase',computation',contents_map' = contained_at laws target in
  let fp' = f'.presentation in
  let a = make_variable ("a",fp.value_type) and b = make_variable ("b",fp'.value_type) in
  let i = make_variable ("i",gp.position_type) and x = make_variable ("x",gp.parameter) in
  let erased = make_equation (make_application (erase,a),make_application (erase',b)) in
  let shaped = make_equation (make_application (fp.shape,a),make_application (fp'.shape,b)) in
  let forward = transitivity (sym (erased_shape erase computation a))
      (transitivity (apply_to_term gp.shape (assumption erased)) (erased_shape erase' computation' b)) in
  let into_a,onto_a,_ = Container.admissibility_rules f a and into_b,onto_b,_ = Container.admissibility_rules f' b in
  let moved = List.map (Rewrite.pure_rewrite_rule [assumption shaped]) [into_a;onto_a] in
  let point = Container_proof.derive_law (contents_map :: contents_map' :: laws.unit_unique :: into_b :: onto_b :: moved)
      (make_iterated_forall ([i;x],make_equation (make_applications (gp.contents,[make_application (erase,a);i;x]),
        make_applications (gp.contents,[make_application (erase',b);i;x])))) in
  let contents = Conversion_proof.by_conversion Conversion_proof.beta_eta
      (make_equation (make_application (gp.contents,make_application (erase,a)),
        make_application (gp.contents,make_application (erase',b))))
      (abstraction_congruence i (abstraction_congruence x (Logic.specialise_list [i;x] point))) in
  let shapes = transitivity (erased_shape erase computation a)
      (transitivity (assumption shaped) (sym (erased_shape erase' computation' b))) in
  let backward = Logic.modus_ponens (Logic.specialise_list [make_application (erase,a);make_application (erase',b)]
      (Container.separating g)) (Logic.conj shapes contents) in
  Logic.generalise_list [a;b] (Logic.implication_antisymmetry_rule (Logic.discharge erased forward)
    (Logic.discharge shaped backward))

(* [⊢ ∀a b R. lifting R a b ⇒ erase a = erase b ∧ (∀i x y. contents a i x
   ⇒ contents b i y ⇒ R x y)], beta-normal: fields the field's relation
   lift relates have equal erasures and related values at each common
   position. *)
let contained_preservation (laws : contained) =
  let fp = laws.field.container.presentation in
  let a = make_variable ("a",fp.value_type) and b = make_variable ("b",fp.value_type) in
  let relation = make_variable ("R",make_function_type (fp.parameter,make_function_type (fp.parameter,prop_type))) in
  let i = make_variable ("i",fp.position_type) in
  let x = make_variable ("x",fp.parameter) and y = make_variable ("y",fp.parameter) in
  let goal = make_iterated_forall ([a;b;relation],make_implication (make_applications (laws.field.lifting,[relation;a;b]),
    make_conjunction (make_equation (make_application (laws.erase,a),make_application (laws.erase,b)),
      make_iterated_forall ([i;x;y],make_implication (make_applications (fp.contents,[a;i;x]),
        make_implication (make_applications (fp.contents,[b;i;y]),make_applications (relation,[x;y]))))))) in
  normal (Container_proof.derive [laws.field.preserves;contained_shapes laws ~target:fp.parameter] goal)

(* [∀i t. contents u i t ⇒ P t], beta-normal: [every P u] read through the
   nested argument's container. *)
let stored_hypothesis laws predicate u =
  normal (Logic.specialise_list [predicate;u] laws.every)

(* [⊢ term] from one of [facts], or as a conjunction of them: the
   universal predicate of a product arrives split into its components'. *)
let rec assumed facts term =
  match List.find_opt (fun fact -> alpha_equal (conclusion fact) term) facts with
  | Some fact -> Some fact
  | None when is_conjunction term ->
      let left,right = destruct_conjunction term in
      Option.bind (assumed facts left) (fun left -> Option.map (Logic.conj left) (assumed facts right))
  | None -> None

(* Each nested argument [u] whose universal predicate [every P u], at [P]
   the induction's predicate, the goal assumes, whole or as the conjuncts
   into which a product's splits, with its laws and that predicate read as
   [∀i t. contents u i t ⇒ P t], beta-normal. *)
let stored_arguments nested predicate (goal : Tactics.goal) =
  let assumed = assumed (List.map snd goal.asl) in
  let candidates = free_variables_each (goal.w :: List.map (fun (_,fact) -> conclusion fact) goal.asl) in
  List.concat_map (fun laws ->
    List.filter_map (fun u ->
      let reading = stored_hypothesis laws predicate u in
      Option.map (fun fact -> laws,u,equality_modus_ponens reading fact) (assumed (left_side (conclusion reading))))
      (List.filter (fun u -> type_equal (type_of u) laws.container.presentation.value_type) candidates)) nested

let nested_hypotheses nested predicate goal =
  List.map (fun (_,_,stored) -> stored) (stored_arguments nested predicate goal)

(* [⊢ ∀u. (∀i t. contents u i t ⇒ P t) ⇒ ∀i rest. ((∃x t. contents u i t ∧
   contents t rest x) = (∃t. contents u i t ∧ enabled (shape t) rest)) ∧
   (∀x y. (∃t. contents u i t ∧ contents t rest x) ∧ (∃t. contents u i t ∧
   contents t rest y) ⇒ x = y)], beta-normal, for [P] the admissibility
   induction's predicate: the paths into a nested argument [u] are those of
   the values it stores, each storing one value since a position of [u]
   stores one value. The search runs with the nested argument's contents
   an opaque variable, so that a composite container, whose contents put an
   existential over the intermediate value, costs it no more than a direct
   one; the result is then read at the container's contents. *)
let nested_admissibility prepared laws predicate =
  let c = prepared.presentation and f = laws.container.presentation in
  let normal_term term = right_side (conclusion (beta_normalise_conversion term)) in
  let contents = make_variable ("contents",type_of f.contents) in
  let u = make_variable ("u",f.value_type) and i = make_variable ("i",f.position_type) in
  let t = make_variable ("t",c.value_type) and t' = make_variable ("t'",c.value_type) in
  let rest = make_variable ("rest",prepared.positions.paths.ty) in
  let x = make_variable ("x",c.parameter) and y = make_variable ("y",c.parameter) in
  let stores t = make_applications (contents,[u;i;t]) in
  let stored = normal_term (make_iterated_forall ([i;t],make_implication (stores t,make_application (predicate,t)))) in
  let functional = make_iterated_forall ([i;t;t'],
    make_implication (make_conjunction (stores t,stores t'),make_equation (t,t'))) in
  let reached x = make_exists (t,make_conjunction (stores t,make_applications (c.contents,[t;rest;x]))) in
  let enabled = make_exists (t,make_conjunction (stores t,
    make_applications (c.enabled,[make_application (c.shape,t);rest]))) in
  let goal = make_iterated_forall ([i;rest],make_conjunction (
    make_equation (make_exists (x,reached x),enabled),
    make_iterated_forall ([x;y],make_implication (make_conjunction (reached x,reached y),make_equation (x,y))))) in
  let proved = Container_proof.derive ~depth:5 [assumption stored;assumption functional] goal in
  let opaque = Logic.discharge functional (Logic.discharge stored proved) in
  let law = normal (instantiate_theorem [f.contents,to_variable contents] opaque) in
  Logic.generalise u (Container_proof.discharge_premise law (Logic.specialise u laws.functional))

(* {!nested_admissibility} at each nested argument {!stored_arguments}
   finds, with its hypothesis discharged. *)
let stored_admissible nested admissible predicate goal =
  List.map (fun (laws,u,stored) ->
    Container_proof.discharge_premise (Logic.specialise u (List.assq laws admissible)) stored)
    (stored_arguments nested predicate goal)

let admissibility prepared =
  let goal,_ = Container.obligations prepared.obligations in
  let positions = prepared.positions in
  let nested = nested_laws prepared in
  let predicate = let value,body = destruct_forall goal in make_abstraction (value,body) in
  let contained = all_contained prepared in
  let rules = prepared.equations @ Datatype.distinct positions.paths @ positions.paths.injective
      @ Datatype.distinct positions.slot_type @ positions.slot_type.injective
      @ List.concat_map (fun laws -> laws.readings) nested
      @ List.map (fun (laws : contained) -> laws.reading) contained in
  let functional = List.map (fun laws -> laws.functional) nested in
  let held = List.map (fun (laws : contained) -> laws.functional) contained in
  let admissible = List.map (fun laws -> laws,nested_admissibility prepared laws predicate) nested in
  let aliases assumptions = List.filter (fun theorem ->
    match as_equation (conclusion theorem) with
    | Some (left,_) -> type_equal (type_of left) positions.paths.ty
        || type_equal (type_of left) positions.slot_type.ty
    | None -> false) assumptions in
  let reduce = Tactics.assum_list (fun assumptions -> Tactics.rewrite_tac (aliases assumptions @ rules)) in
  let split datatype (goal : Tactics.goal) =
    match List.find_opt (fun variable -> type_equal (type_of variable) datatype.Datatype.ty) (free_variables goal.w) with
    | None -> Tactics.all_tac goal
    | Some variable -> Tactics.strip_assume_tac (Logic.specialise variable datatype.cases) goal in
  let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem))
      (term_support goal) (prepared.erasure.source.induct :: positions.paths.cases :: positions.slot_type.cases
        :: rules @ functional @ held @ List.map (fun laws -> laws.every) nested) in
  (* A value stored in a nested argument is read back through its
     container, whose positions each store one value, as do a field's. *)
  let finish (goal : Tactics.goal) =
    let stored = stored_admissible nested admissible predicate goal in
    Tactics.assum_list (fun assumptions -> Iprover.iprover ~depth:3 (stored @ held @ assumptions)) goal in
  Tactics.prove ~bound goal Tactics.(
    Datatype.induction_tactic prepared.erasure.source >> repeat conj_tac >>
    repeat (gen_tac <|> disch_then strip_assume_tac) >>
    split positions.paths >> reduce >> split positions.slot_type >> reduce >> finish)

(* [⊢ ∀u u'. (∀i t. contents u i t ⇒ P t) ⇒ (∀i rest element. (∃t.
   contents u i t ∧ contents t rest element) = (∃t. contents u' i t ∧
   contents t rest element)) ⇒ map shape u = map shape u' ⇒ u = u'], for
   [P] the separation's induction predicate: two nested arguments whose
   erasures agree, and whose stored values store the same values at each
   path, store at each position values of equal shape and contents, which
   the hypothesis identifies, so that they are related by equality. *)
let nested_separation prepared laws predicate =
  let c = prepared.presentation and f = laws.container and nesting = laws.nesting in
  let u = make_variable ("u",f.presentation.value_type) and u' = make_variable ("u'",f.presentation.value_type) in
  let i = make_variable ("i",f.presentation.position_type) in
  let t = make_variable ("t",c.value_type) and t' = make_variable ("t'",c.value_type) in
  let rest = make_variable ("rest",prepared.positions.paths.ty) and element = make_variable ("element",c.parameter) in
  let stored value t = make_applications (f.presentation.contents,[value;i;t]) in
  let hypothesis = right_side (conclusion (stored_hypothesis laws predicate u)) in
  let reads value = make_exists (t,make_conjunction (stored value t,make_applications (c.contents,[t;rest;element]))) in
  let agree = make_iterated_forall ([i;rest;element],make_equation (reads u,reads u')) in
  let public value = public_map nesting c.shape value in
  let shapes = make_equation (left_side (conclusion (public u)),left_side (conclusion (public u'))) in
  (* The containers' shapes agree, since a map preserves its argument's. *)
  let x = make_variable ("x",c.value_type) and y = make_variable ("y",c.shape_type) in
  let relation = make_abstractions ([x;y],make_equation (y,make_application (c.shape,x))) in
  let preserved value =
    let law = Logic.specialise_matching_list [relation;c.shape;value] nesting.related_map in
    let premise,_ = destruct_implication (conclusion law) in
    Logic.left_conjunct (Container_proof.discharge_premise law (Container_proof.derive [] premise)) in
  let images = transitivity (sym (public u)) (transitivity (assumption shapes) (public u')) in
  let shape_equal = transitivity (preserved u) (sym (Rewrite.pure_rewrite_rule [sym images] (preserved u'))) in
  (* Values at a common position have equal shapes and contents. *)
  let pair property = make_iterated_forall ([i;t;t'],make_implication (
    make_conjunction (stored u t,stored u' t'),property)) in
  let graph = stored_graph nesting ~u ~i c.shape (public u) in
  (* Erasures that are functions are equal pointwise, as the beta-normal
     graph reads them. *)
  let pointwise = match as_function_type (type_of (left_side shapes)) with
    | Some (domain,_) ->
        let x = variant (free_variables shapes) (make_variable ("x",domain)) in
        [normal (Logic.generalise x (apply_to_theorem (assumption shapes) x))]
    | None -> [] in
  let moved = Rewrite.pure_rewrite_rule (assumption shapes :: pointwise) (Logic.specialise u graph) in
  let shape_points = Container_proof.derive ~opaque:laws.opaque [moved;graph;laws.functional]
      (pair (make_equation (make_application (c.shape,t),make_application (c.shape,t')))) in
  let contents_goal = pair (make_equation (make_application (c.contents,t),make_application (c.contents,t'))) in
  let bound = World.join (term_support contents_goal) (grade laws.functional) in
  let contents_points = Logic.modus_ponens (Tactics.prove ~bound (make_implication (agree,contents_goal)) Tactics.(
    disch_tac >> repeat gen_tac >> disch_then strip_assume_tac >> fun_ext_tac >> gen_tac >> fun_ext_tac >> gen_tac >>
    assum_list (fun assumptions -> Iprover.iprover ~depth:4 (laws.functional :: assumptions)))) (assumption agree) in
  (* The hypothesis at a value stored in [u] identifies it with the value
     stored at the same position of [u'], of equal shape and contents. *)
  let points =
    let both = make_conjunction (stored u t,stored u' t') in
    let at theorem = Logic.modus_ponens (Logic.specialise_list [i;t;t'] theorem) (assumption both) in
    let separated = Container_proof.discharge_premise (Logic.specialise_list [i;t] (assumption hypothesis))
        (Logic.left_conjunct (assumption both)) in
    let equal = Container_proof.discharge_premise (Logic.specialise t' separated)
        (Logic.conj (at shape_points) (at contents_points)) in
    Logic.generalise_list [i;t;t'] (Logic.discharge both equal) in
  let equality = instantiate_type_variables [c.value_type,to_type_variable nesting.hole]
      (Container.related_equality nesting.container) in
  let equality = Logic.specialise_list [u;u'] equality in
  let related = Conversion_proof.by_normal (left_side (conclusion equality)) (Logic.conj shape_equal points) in
  Logic.generalise_list [u;u'] (Logic.discharge hypothesis (Logic.discharge agree
    (Logic.discharge shapes (equality_modus_ponens equality related))))

(* [map shape u = s ∧ (∀i rest x. (∃t. contents u i t ∧ contents t rest x) =
   read i rest x)]: the nested argument [u] erases to [s], and its paths
   through each container position store what [read] says. *)
let nested_constraint prepared laws ~u ~s read =
  let c = prepared.presentation and f = laws.container in
  let avoid = free_variables u @ free_variables s in
  let i = variant avoid (make_variable ("i",f.presentation.position_type)) in
  let rest = variant (i :: avoid) (make_variable ("rest",prepared.positions.paths.ty)) in
  let x = variant (i :: rest :: avoid) (make_variable ("x",c.parameter)) in
  let t = variant (i :: rest :: x :: avoid) (make_variable ("t",c.value_type)) in
  let image = left_side (conclusion (public_map laws.nesting c.shape u)) in
  make_conjunction (make_equation (image,s),make_iterated_forall ([i;rest;x],make_equation (
    make_exists (t,make_conjunction (make_applications (f.presentation.contents,[u;i;t]),
      make_applications (c.contents,[t;rest;x]))),read i rest x)))

(* [⊢ ∀s graph. (∀i σ. contents s i σ ⇒ P σ) ⇒ (∀i rest. ((∃x. graph i rest
   x) = (∃σ. contents s i σ ∧ enabled σ rest)) ∧ (∀x y. graph i rest x ∧
   graph i rest y ⇒ x = y)) ⇒ ∃u. map shape u = s ∧ (∀i rest x. (∃t.
   contents u i t ∧ contents t rest x) = graph i rest x)], for [s] a nested
   argument of a shape, [graph i] the graph read along the paths through
   its position [i], and [P] the existence's induction predicate. The
   values realising each [graph i] at the shapes stored in [s] form an
   admissible graph of the container at the datatype, by [separating], and
   the value realising it is the argument sought. *)
let nested_existence prepared laws ~separating predicate =
  let c = prepared.presentation and nesting = laws.nesting and f = laws.container in
  let at_shape = [c.shape_type,to_type_variable nesting.hole] in
  let g = Container.instantiate at_shape nesting.container in
  let s = make_variable ("s",g.presentation.value_type) and u = make_variable ("u",f.presentation.value_type) in
  let i = make_variable ("i",f.presentation.position_type) and rest = make_variable ("rest",prepared.positions.paths.ty) in
  let x = make_variable ("x",c.parameter) and y = make_variable ("y",c.parameter) in
  let t = make_variable ("t",c.value_type) and sigma = make_variable ("σ",c.shape_type) in
  let path_graph = make_function_type (prepared.positions.paths.ty,make_function_type (c.parameter,prop_type)) in
  let graph = make_variable ("graph",make_function_type (f.presentation.position_type,path_graph)) in
  let at = make_application (graph,i) in
  let stored_shape sigma = make_applications (g.presentation.contents,[s;i;sigma]) in
  let shape_of t = make_application (c.shape,t) and contents_of t = make_application (c.contents,t) in
  let hypothesis = right_side (conclusion (normal (Logic.specialise_list [predicate;s] laws.shape_every))) in
  let admissible = make_iterated_forall ([i;rest],make_conjunction (
    make_equation (make_exists (x,make_applications (graph,[i;rest;x])),
      make_exists (sigma,make_conjunction (stored_shape sigma,make_applications (c.enabled,[sigma;rest])))),
    make_iterated_forall ([x;y],make_implication (make_conjunction (make_applications (graph,[i;rest;x]),
      make_applications (graph,[i;rest;y])),make_equation (x,y))))) in
  let into_s,onto_s,functional_s = Container.admissibility_rules g s in
  (* Each shape stored in [s] is realised at the graph through its position. *)
  let realised =
    let law = normal (Logic.specialise at (Container_proof.discharge_premise
        (Logic.specialise_list [i;sigma] (assumption hypothesis)) (assumption (stored_shape sigma)))) in
    let premise,_ = destruct_implication (conclusion law) in
    let premise = Container_proof.derive ~opaque:laws.opaque [assumption admissible;functional_s;assumption (stored_shape sigma)] premise in
    Logic.generalise_list [i;sigma] (Logic.discharge (stored_shape sigma) (Logic.modus_ponens law premise)) in
  let selection = make_abstractions ([i;t],make_conjunction (stored_shape (shape_of t),
    make_equation (contents_of t,at))) in
  let shape = make_application (g.presentation.shape,s) in
  let functional =
    let t' = make_variable ("t'",c.value_type) in
    let both = make_conjunction (make_applications (selection,[i;t]),make_applications (selection,[i;t'])) in
    let left,right = Logic.conjunct_pair (beta_rule (assumption both)) in
    let shapes = Container_proof.discharge_premise (Logic.specialise_list [i;shape_of t;shape_of t'] functional_s)
        (Logic.conj (Logic.left_conjunct left) (Logic.left_conjunct right)) in
    let contents = transitivity (Logic.right_conjunct left) (sym (Logic.right_conjunct right)) in
    let equal = Logic.modus_ponens (Logic.specialise_list [t;t'] separating) (Logic.conj shapes contents) in
    Logic.generalise_list [i;t;t'] (Logic.discharge both equal) in
  let selected = Container.admissible_by ~opaque:laws.opaque f.presentation shape selection ~domain:[into_s;onto_s;realised] ~functional in
  let representation = Logic.specialise_list [shape;selection] f.representation in
  let realisation = Logic.existence (Container_proof.discharge_premise representation selected) in
  let realises = make_conjunction (make_equation (make_application (f.presentation.shape,u),shape),
    make_equation (make_application (f.presentation.contents,u),selection)) in
  let shape_law,contents_law = Logic.conjunct_pair (assumption realises) in
  (* The argument's erasure is [s], by the container's separation. *)
  let public = public_map nesting c.shape u in
  let relation = let v = make_variable ("v",c.value_type) and w = make_variable ("w",c.shape_type) in
    make_abstractions ([v;w],make_equation (w,make_application (c.shape,v))) in
  let preserved =
    let law = Logic.specialise_matching_list [relation;c.shape;u] nesting.related_map in
    let premise,_ = destruct_implication (conclusion law) in
    Logic.left_conjunct (Container_proof.discharge_premise law (Container_proof.derive [] premise)) in
  let preserved = Rewrite.pure_rewrite_rule [sym public] preserved in
  let image = left_side (conclusion public) in
  let shapes = transitivity (sym preserved) shape_law in
  (* The contents law pointwise and beta-normal, as the stored graph reads
     a composite container's contents. *)
  let stored_law = normal (Logic.generalise_list [i;t] (apply_to_theorem (apply_to_theorem contents_law i) t)) in
  let read = normal (Rewrite.pure_rewrite_rule [contents_law;stored_law]
      (Logic.specialise u (stored_graph nesting ~u ~i c.shape (public_map nesting c.shape u)))) in
  let point = Container_proof.derive_law ~opaque:laws.opaque [read;realised] (make_iterated_forall ([i;sigma],make_equation (
    make_applications (g.presentation.contents,[image;i;sigma]),stored_shape sigma))) in
  let contents = Conversion_proof.by_normal
      (make_equation (make_application (g.presentation.contents,image),make_application (g.presentation.contents,s)))
      (abstraction_congruence i (abstraction_congruence sigma (Logic.specialise_list [i;sigma] point))) in
  let erasure = Logic.modus_ponens (Logic.specialise_list [image;s] (Container.separating g)) (Logic.conj shapes contents) in
  (* A path through position [i] stores what [graph i] does. *)
  let congruent = let equal = make_equation (contents_of t,at) in
    Logic.generalise_list [t;i;rest;x] (Logic.discharge equal
      (apply_to_theorem (apply_to_theorem (assumption equal) rest) x)) in
  let constraint_ = nested_constraint prepared laws ~u ~s (fun i rest x -> make_applications (graph,[i;rest;x])) in
  let reads = snd (destruct_conjunction constraint_) in
  let unfold = then_conversion (Rewrite.pure_rewrite_conversion [contents_law]) beta_normalise_conversion reads in
  let selected_reads = Container_proof.derive_law ~opaque:laws.opaque [congruent;assumption admissible;realised] (right_side (conclusion unfold)) in
  let target = make_exists (u,constraint_) in
  let reads = equality_modus_ponens (sym unfold) selected_reads in
  let result = Logic.choose u realisation (Logic.exists target u (Logic.conj erasure reads)) in
  Logic.generalise_list [s;graph] (Logic.discharge hypothesis (Logic.discharge admissible result))

(* The existence's induction predicate on shapes. *)
let existence_predicate prepared =
  let c = prepared.presentation in
  let shape = make_variable ("shape",c.shape_type) and value = make_variable ("value",c.value_type) in
  let graph = make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type))) in
  make_abstraction (shape,make_forall (graph,make_implication (Container.admissible c shape graph,
    make_exists (value,make_conjunction (make_equation (make_application (c.shape,value),shape),
      make_equation (make_application (c.contents,value),graph))))))

let separating prepared =
  let c = prepared.presentation and datatype = prepared.erasure.source in
  let left = make_variable ("left",c.value_type) and right = make_variable ("right",c.value_type) in
  let condition = make_conjunction (make_equation (make_application (c.shape,left),make_application (c.shape,right)),
      make_equation (make_application (c.contents,left),make_application (c.contents,right))) in
  let goal = make_iterated_forall ([left;right],make_implication (condition,make_equation (left,right))) in
  let positions = prepared.positions in
  let nested = nested_laws prepared in
  let predicate = let value,body = destruct_forall goal in make_abstraction (value,body) in
  let rules = prepared.equations @ Datatype.distinct prepared.erasure.target @ prepared.erasure.target.injective
      @ Datatype.distinct positions.paths @ positions.paths.injective @ Datatype.distinct positions.slot_type
      @ List.concat_map (fun laws -> laws.readings) nested in
  let separations = List.map (fun laws -> laws,lazy (nested_separation prepared laws predicate)) nested in
  let fields = List.map (fun laws -> laws,lazy (contained_separation laws)) (all_contained prepared) in
  let constructor_case (goal : Tactics.goal) =
    let _,right = destruct_equation goal.w in
    Tactics.strip_assume_tac (Logic.specialise right datatype.cases) goal in
  let finish (goal : Tactics.goal) =
    let assumptions = List.map snd goal.asl in
    let aliases = List.filter (fun theorem -> match as_equation (conclusion theorem) with
      | Some (left,_) -> type_equal (type_of left) c.value_type
      | None -> false) assumptions in
    let assumptions = List.map (Rewrite.pure_rewrite_rule aliases) assumptions in
    let left,right = destruct_equation (right_side (conclusion (Rewrite.pure_rewrite_conversion aliases goal.w))) in
    let constructor,left_arguments = strip_applications left and other,right_arguments = strip_applications right in
    let normalized = List.map (Rewrite.rewrite_rule rules) assumptions in
    let stored = nested_hypotheses nested predicate goal in
    let facts = if not (term_equal constructor other) then normalized else
      let index = List.find_index (fun (candidate : Datatype.constructor) -> term_equal candidate.constant constructor)
          datatype.constructors |> Internal_error.expected "the constructor's position" in
      let metadata = Internal_error.nth datatype.constructors index and slots = Internal_error.nth positions.slots index in
      let contents = List.find (fun theorem ->
        alpha_equal (conclusion theorem) (make_equation (make_application (c.contents,left),make_application (c.contents,right)))) assumptions in
      let position = variant (free_variables (conclusion contents)) (make_variable ("position",c.position_type)) in
      let element = variant (position :: free_variables (conclusion contents)) (make_variable ("element",c.parameter)) in
      (* Fields of equal erasures storing the same values at each
         position of their container are equal. *)
      let held j (laws : contained) left right =
        let within = Internal_error.expected "the position" (Internal_error.nth (Internal_error.nth positions.within index) j) in
        let inner = variant (position :: element :: free_variables (conclusion contents))
            (make_variable ("inner",laws.field.container.presentation.position_type)) in
        let point = Rewrite.rewrite_rule rules (apply_to_theorem (apply_to_theorem contents
            (make_application (within,inner))) element) in
        let lemma = Logic.specialise_list [left;right] (Lazy.force (List.assq laws fields)) in
        let erased,rest = destruct_implication (conclusion lemma) in
        let agree,_ = destruct_implication rest in
        let agreement = Container_proof.derive_law [Logic.generalise_list [inner;element] point] agree in
        Logic.discharge erased (Logic.modus_ponens (Logic.undischarge lemma) agreement) in
      let equalities = List.filter_map (fun (j,kind,slot,left,right) ->
        match contained_argument prepared index j with Some laws -> Some (held j laws left right) | None ->
        match kind,slot with
        | Datatype.Field _,None -> None
        | Field _,Some slot -> Some (Rewrite.rewrite_rule rules
            (apply_to_theorem (apply_to_theorem contents (make_application (positions.here,slot))) left))
        | Rec,Some slot ->
            let nested = make_applications (positions.descend,[slot;position]) in
            let point = Rewrite.rewrite_rule rules (apply_to_theorem (apply_to_theorem contents nested) element) in
            let equal = abstraction_congruence position (abstraction_congruence element point) in
            let expected = make_equation (make_application (c.contents,left),make_application (c.contents,right)) in
            let normalize = Conversion_proof.beta_eta in
            Some (equality_modus_ponens (sym (normalize expected)) (conversion_rule normalize equal))
        | Datatype.Nested nesting,_ ->
            (* Equal erasures and equal paths through the container
               identify the nested arguments. *)
            let laws,lemma = List.find (fun (laws,_) -> laws.nesting == nesting) separations in
            let into = Internal_error.expected "the position" (Internal_error.nth (Internal_error.nth positions.into index) j) in
            let inner = variant (position :: element :: free_variables (conclusion contents))
                (make_variable ("inner",laws.container.presentation.position_type)) in
            let point = Rewrite.rewrite_rule rules (apply_to_theorem (apply_to_theorem contents
                (make_applications (into,[inner;position]))) element) in
            let lemma = Logic.specialise_list [left;right] (Lazy.force lemma) in
            let hypothesis,rest = destruct_implication (conclusion lemma) in
            let agree,_ = destruct_implication rest in
            let agreement = Container_proof.derive_law [Logic.generalise_list [inner;position;element] point] agree in
            let hypothesis = List.find (fun fact -> alpha_equal (conclusion fact) hypothesis) stored in
            Some (Logic.modus_ponens (Logic.modus_ponens lemma hypothesis) agreement)
        | Rec,None -> assert false)
          (List.mapi (fun j ((kind,slot),(left,right)) -> j,kind,slot,left,right)
            (List.combine (List.combine metadata.arguments slots) (List.combine left_arguments right_arguments))) in
      normalized @ equalities in
    Tactics.(rewrite_tac (aliases @ Datatype.distinct datatype @ datatype.injective) >> repeat conj_tac >>
      Iprover.iprover ~depth:3 facts) goal in
  let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem))
      (term_support goal) (datatype.induct :: datatype.cases :: Datatype.distinct datatype @ datatype.injective @ rules) in
  Tactics.prove ~bound goal Tactics.(
    Datatype.induction_tactic datatype >> repeat conj_tac >> repeat (gen_tac <|> disch_then strip_assume_tac) >>
    constructor_case >> finish)

let nested_realisations prepared =
  let separating = separating prepared and predicate = existence_predicate prepared in
  List.map (fun laws -> nested_existence prepared laws ~separating predicate) (nested_laws prepared)

let realisation_from_inclusion prepared =
  Container.realisation_from_inclusion prepared.presentation (admissibility prepared)

let mapping_equations prepared ~container ~(mapping : Container_map.t) =
  let c = prepared.presentation and parameter = mapping.target_parameter in
  let substitution = [parameter,to_type_variable c.parameter] in
  let target = Container.instantiate substitution container in
  let target_c = target.presentation in
  let f = make_variable ("f",make_function_type (c.parameter,parameter)) in
  let equality_law = Container.realisation_from_inclusion target_c target.admissibility in
  let separated = Container.separating target in
  let rules = prepared.equations @ List.map (instantiate_type_variables substitution) prepared.equations
      @ Datatype.distinct prepared.positions.paths @ prepared.positions.paths.injective @ Datatype.distinct prepared.positions.slot_type in
  let nested = nested_laws prepared in
  let rules = rules @ List.concat_map (fun laws ->
      laws.readings @ List.map (instantiate_type_variables substitution) laws.readings) nested in
  let normalize = Conversion_proof.beta_eta in
  let mapped_by = make_application (mapping.constant,f) in
  (* A nested argument maps by its container's map of the datatype's map:
     its erasure is unchanged, and it stores the images of what it stored. *)
  let nested_facts (nesting : Datatype_registry.nesting) argument =
    let laws = List.find (fun laws -> laws.nesting == nesting) nested in
    let i = make_variable ("i",laws.container.presentation.position_type) in
    let public = public_map nesting mapped_by argument in
    let x = make_variable ("x",c.value_type) in
    let composition = normal (Logic.specialise_matching_list [mapped_by;target_c.shape;argument] nesting.composition) in
    let pointwise = Logic.left_conjunct (Logic.specialise_list [f;x] mapping.computation) in
    let preserved = abstraction_congruence x pointwise in
    let preserved = transitivity preserved (Matching.eta_conversion (right_side (conclusion preserved))) in
    (* A container whose map applies its function, as a product's does, has
       it applied to each stored value once beta-normal; a function's map
       already does so on the left, so only the right side is rewritten. *)
    let shapes = conversion_rule (operand_conversion (Rewrite.pure_rewrite_conversion
        [preserved;Logic.generalise x pointwise])) composition in
    let path = make_variable ("rest",prepared.positions.paths.ty) and y = make_variable ("y",parameter) in
    let z = make_variable ("z",c.parameter) and t = make_variable ("t",target_c.value_type) in
    let stored = Logic.right_conjunct (Logic.specialise_list [f;x] mapping.computation) in
    let stored = Logic.generalise_list [x;path;y] (normal (apply_to_theorem (apply_to_theorem stored path) y)) in
    let image = left_side (conclusion public) in
    let target_container = Container.instantiate [target_c.value_type,to_type_variable nesting.hole] nesting.container in
    let read = Container_proof.derive [stored_graph nesting ~u:argument ~i mapped_by public;stored]
        (make_iterated_forall ([i;path;y],make_implication (
          make_exists (t,make_conjunction (make_applications (target_container.presentation.contents,[image;i;t]),
            make_applications (target_c.contents,[t;path;y]))),
          make_exists (z,make_conjunction (
            make_exists (x,make_conjunction (make_applications (laws.container.presentation.contents,[argument;i;x]),
              make_applications (c.contents,[x;path;z]))),
            make_equation (y,make_application (f,z))))))) in
    image,shapes,read in
  (* A field holding the live parameter inside another type maps by its
     own map, whose image erases as the field does, and stores the images
     of what the field stored. *)
  let held_map (laws : contained) = instantiate [parameter,to_type_variable laws.field.mapping.target_parameter]
      laws.field.mapping.constant in
  (* Stated at the field [argument] itself: stated generally, a rewrite
     could instantiate them at a nested argument stored in the same
     container. *)
  let held_facts (laws : contained) argument =
    let x = make_variable ("x",parameter) in
    let erase = make_abstraction (x,singleton laws) in
    let composition = Container_map.composition_law laws.field.container laws.field.mapping in
    let contents_map = instantiate_type_variables [parameter,to_type_variable laws.field.mapping.target_parameter]
        (Container_map.contents_map laws.field.container laws.field.mapping) in
    let variables,law = Logic.specialise_all_variables [] (Logic.specialise_list [f;argument] contents_map) in
    normal (Logic.specialise_matching_list [f;erase;argument] composition),
    Logic.generalise_list variables (fst (Logic.equality_implication_rule law)) in
  let transport = Conversion_proof.by_conversion normalize in
  List.mapi (fun index (constructor : Datatype.constructor) ->
    let arguments = List.mapi (fun i -> function
      | Datatype.Field ty -> make_variable ("argument" ^ string_of_int i,ty)
      | Datatype.Nested _ as kind -> make_variable ("child" ^ string_of_int i,Datatype.argument_type c.value_type kind)
      | Rec -> make_variable ("child" ^ string_of_int i,c.value_type)) constructor.arguments in
    let source = make_applications (constructor.constant,arguments) in
    let mapped = make_applications (mapping.constant,[f;source]) in
    let held = List.concat (List.mapi (fun j laws -> match laws with
      | Some laws -> [held_facts laws (Internal_error.nth arguments j)]
      | None -> []) (Internal_error.nth prepared.contained index)) in
    let fields = List.mapi (fun j (kind,argument) ->
      match contained_argument prepared index j with
      | Some laws -> make_applications (held_map laws,[f;argument])
      | None -> match kind with
      | Datatype.Field ty when type_equal ty c.parameter -> make_application (f,argument)
      | Field _ -> argument
      | Datatype.Nested nesting -> let image,_,_ = nested_facts nesting argument in image
      | Rec -> make_applications (mapping.constant,[f;argument])) (List.combine constructor.arguments arguments) in
    let candidate = make_applications (instantiate substitution constructor.constant,fields) in
    let children = List.filter_map (fun (kind,argument) -> match kind with
      | Datatype.Nested _ -> None
      | Datatype.Rec -> Some (Logic.specialise_list [f;argument] mapping.computation)
      | Field _ -> None) (List.combine constructor.arguments arguments) in
    let nested_arguments = List.filter_map (fun (kind,argument) -> match kind with
      | Datatype.Nested nesting -> let _,shapes,read = nested_facts nesting argument in Some (shapes,read)
      | Field _ | Rec -> None) (List.combine constructor.arguments arguments) in
    let shape = make_application (c.shape,source) in
    let graph = Container_graph.transport f (make_application (c.contents,source)) in
    let law = Logic.specialise_list [f;source] mapping.computation in
    let admissible = Rewrite.pure_rewrite_rule [Logic.left_conjunct law;Logic.right_conjunct law]
        (Logic.specialise mapped target.admissibility) in
    let condition = Container.admissible target_c shape graph in
    let admissible = transport condition admissible in
    let computation = List.concat_map Logic.conjuncts children @ List.map fst nested_arguments
        @ List.map fst held @ rules in
    let stored = List.map (fun (_,read) -> Container_proof.curried read) nested_arguments @ List.map snd held in
    let shape_goal = make_equation (make_application (target_c.shape,candidate),shape) in
    let shape_equal = equality_modus_ponens (sym (Rewrite.rewrite_conversion computation shape_goal)) Logic.truth in
    let position = make_variable ("position",c.position_type) and element = make_variable ("element",parameter) in
    let inclusion_goal = make_iterated_forall ([position;element],make_implication (
      make_applications (target_c.contents,[candidate;position;element]),make_applications (graph,[position;element]))) in
    let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem))
        (term_support inclusion_goal) (computation @ stored) in
    let inclusion = Tactics.prove ~bound inclusion_goal Tactics.(
      beta_tac >> rewrite_tac computation >> repeat (gen_tac <|> disch_then strip_assume_tac) >>
      assum_list (fun assumptions -> rewrite_tac assumptions >> rewrite_tac computation >>
        Iprover.iprover ~depth:5 (stored @ assumptions))) in
    let equal = Logic.modus_ponens (Logic.specialise_list [candidate;shape;graph] equality_law)
        (Logic.conj shape_equal (Logic.conj admissible inclusion)) in
    let same_shape = transitivity (Logic.left_conjunct law) (sym shape_equal) in
    let same_contents = transitivity (Logic.right_conjunct law) (sym equal) in
    Logic.generalise_list (f :: arguments) (Logic.modus_ponens (Logic.specialise_list [mapped;candidate] separated)
      (Logic.conj same_shape same_contents))) prepared.erasure.source.constructors

(* The public relation lift of a nested argument's container at the
   datatype on both sides. *)
let public_related prepared (nesting : Datatype_registry.nesting) =
  let c = prepared.presentation in
  match nesting.relation with
  | Ok lift -> lift,instantiate [c.value_type,to_type_variable nesting.hole;c.value_type,to_type_variable nesting.target] lift.related
  | Error reason -> Refusal.refuse ("recursive container: a nested argument's container has no public relation lift: " ^ reason)

(* [⊢ ∀u u' R. every P u ⇒ related (relator R) u u' ⇒ map shape u = map
   shape u' ∧ (∀i rest x y. (∃t. contents u i t ∧ contents t rest x) ⇒
   (∃t. contents u' i t ∧ contents t rest y) ⇒ R x y)], for [P] the
   preservation's induction predicate and [related] the nested argument's
   public relation lift. Children related by the relator have equal
   shapes, so the lift relates the arguments' erasures by equality; and
   values stored along a common path through a common position are
   related, stated {!Container_proof.curried}. *)
let nested_preservation prepared laws (relator : relator) predicate =
  let c = prepared.presentation and f = laws.container and nesting = laws.nesting in
  let lift,public = public_related prepared nesting in
  let relation = make_variable ("R",make_function_type (c.parameter,make_function_type (c.parameter,prop_type))) in
  let u = make_variable ("u",f.presentation.value_type) and u' = make_variable ("u'",f.presentation.value_type) in
  let i = make_variable ("i",f.presentation.position_type) and rest = make_variable ("rest",prepared.positions.paths.ty) in
  let x = make_variable ("x",c.parameter) and y = make_variable ("y",c.parameter) in
  let t = make_variable ("t",c.value_type) and t' = make_variable ("t'",c.value_type) in
  let related_by = make_application (relator.constant,relation) in
  let related = make_applications (public,[related_by;u;u']) in
  let stored = stored_hypothesis laws predicate u in
  let every = left_side (conclusion stored) in
  (* Values stored along a common path are related. *)
  let reads value t x = make_exists (t,make_conjunction (make_applications (f.presentation.contents,[value;i;t]),
    make_applications (c.contents,[t;rest;x]))) in
  let contents_goal = make_iterated_forall ([i;rest;x;y],make_implication (reads u t x,
    make_implication (reads u' t' y,make_applications (relation,[x;y])))) in
  let unfolded = normal (Logic.specialise_matching_list [related_by;u;u'] lift.related_law) in
  let contents = Container_proof.derive ~opaque:laws.opaque [equality_modus_ponens stored (assumption every);
    equality_modus_ponens unfolded (Conversion_proof.by_normal (left_side (conclusion unfolded)) (assumption related))]
    contents_goal in
  (* Related children have equal shapes, so the lift relates the erasures
     by equality. *)
  let a = make_variable ("a",c.value_type) and b = make_variable ("b",c.value_type) in
  let shape_of value = make_application (c.shape,value) in
  let same_shape = make_abstractions ([a;b],make_equation (shape_of a,shape_of b)) in
  let mono = Logic.specialise_matching_list [related_by;same_shape;u;u'] lift.related_mono_member in
  let members = normal (Logic.specialise_matching_list [predicate;u] nesting.every_member) in
  let premise,_ = destruct_implication (conclusion mono) in
  let pointwise = Container_proof.derive [equality_modus_ponens members (assumption every)] premise in
  let shapes_related = Container_proof.discharge_premise (Container_proof.discharge_premise mono pointwise) (assumption related) in
  let image value = left_side (conclusion (public_map nesting c.shape value)) in
  let sigma = make_variable ("σ",c.shape_type) and tau = make_variable ("τ",c.shape_type) in
  let equal = make_abstractions ([sigma;tau],make_equation (sigma,tau)) in
  let left_law = normal (Logic.specialise_matching_list [equal;c.shape;u;image u'] lift.related_map_left) in
  let erased = make_abstractions ([a;tau],make_equation (shape_of a,tau)) in
  let right_law = normal (Logic.specialise_matching_list [erased;c.shape;u';u] lift.related_map_right) in
  let related_images = equality_modus_ponens (sym left_law) (Conversion_proof.by_normal (right_side (conclusion left_law))
      (equality_modus_ponens (sym right_law) (Conversion_proof.by_normal (right_side (conclusion right_law)) shapes_related))) in
  let equality = Logic.specialise_matching_list [image u;image u'] lift.related_equality in
  let shapes = equality_modus_ponens equality (Conversion_proof.by_normal (left_side (conclusion equality)) related_images) in
  Logic.generalise_list [u;u';relation] (Logic.discharge every (Logic.discharge related (Logic.conj shapes (Container_proof.curried contents))))

let relation_preserves prepared (relator : relator) =
  let c = prepared.presentation and positions = prepared.positions in
  let left = make_variable ("left",c.value_type) and right = make_variable ("right",c.value_type) in
  let relation = make_variable ("R",make_function_type (c.parameter,make_function_type (c.parameter,prop_type))) in
  let goal = make_iterated_forall ([left;relation;right],make_implication (
    make_applications (relator.constant,[relation;left;right]),Container.related c relation left right)) in
  let position_rules = Datatype.distinct positions.paths @ positions.paths.injective
      @ Datatype.distinct positions.slot_type @ positions.slot_type.injective in
  let nested = nested_laws prepared in
  let predicate = let value,body = destruct_forall goal in make_abstraction (value,body) in
  let rules = prepared.equations @ position_rules @ prepared.erasure.target.injective
      @ List.concat_map (fun laws -> laws.readings) nested in
  let preservations = List.map (fun laws -> laws,lazy (nested_preservation prepared laws relator predicate)) nested in
  (* A nested argument's children related by the relator give its
     erasure and its stored values, through its induction hypothesis. The
     relation lift and the universal predicate are found whole, or as the
     conjuncts into which a product's split. *)
  let nested_children (goal : Tactics.goal) =
    let assumptions = List.map snd goal.asl in
    let variables = free_variables_of_list (goal.w :: List.map conclusion assumptions) in
    let relations = List.filter (fun variable -> type_equal (type_of variable) (type_of relation)) variables in
    let assumed term = assumed assumptions (right_side (conclusion (beta_normalise_conversion term))) in
    let facts = List.concat_map (fun (laws,lemma) ->
      let arguments = List.filter (fun variable ->
        type_equal (type_of variable) laws.container.presentation.value_type) variables in
      List.concat_map (fun relation -> List.concat_map (fun u -> List.filter_map (fun u' ->
        let lemma = Logic.specialise_list [u;u';relation] (Lazy.force lemma) in
        let every,rest = destruct_implication (conclusion lemma) in
        let related,_ = destruct_implication rest in
        match assumed every,assumed related with
        | Some every,Some related ->
            Some (Container_proof.discharge_premise (Container_proof.discharge_premise lemma every) related)
        | _ -> None) arguments) arguments) relations) preservations in
    Tactics.every (List.map Tactics.strip_assume_tac facts) goal in
  (* A field related by its own relation lift has the related field's
     erasure and related values at each common position. *)
  let held = List.map (fun laws -> laws,lazy (contained_preservation laws)) (all_contained prepared) in
  let held_children (goal : Tactics.goal) =
    let assumptions = List.map snd goal.asl in
    let variables = free_variables_of_list (goal.w :: List.map conclusion assumptions) in
    let relations = List.filter (fun variable -> type_equal (type_of variable) (type_of relation)) variables in
    let facts = List.concat_map (fun ((laws : contained),lemma) ->
      let arguments = List.filter (fun variable ->
        type_equal (type_of variable) laws.field.container.presentation.value_type) variables in
      List.concat_map (fun relation -> List.concat_map (fun a -> List.filter_map (fun b ->
        let lemma = Logic.specialise_list [a;b;relation] (Lazy.force lemma) in
        let related,_ = destruct_implication (conclusion lemma) in
        Option.map (Container_proof.discharge_premise lemma) (assumed assumptions related)) arguments) arguments) relations) held in
    Tactics.every (List.map Tactics.strip_assume_tac facts) goal in
  let children (goal : Tactics.goal) =
    let assumptions = List.map snd goal.asl in
    let semantic = List.filter_map (fun fact ->
      let head,arguments = strip_applications (conclusion fact) in
      if not (term_equal head relator.constant) then None else
      match arguments with
      | [relation;_;right] -> List.find_map (fun induction -> try
          let applied = Logic.specialise_list [relation;right] induction in
          let premise,_ = destruct_implication (conclusion applied) in
          if alpha_equal premise (conclusion fact) then Some (Logic.modus_ponens applied fact) else None
          with Refusal.Refused _ -> None) assumptions
      | _ -> None) assumptions in
    Tactics.every (List.map Tactics.strip_assume_tac semantic) goal in
  let reduce = Tactics.assum_list (fun assumptions ->
    let aliases = List.filter (fun theorem -> match as_equation (conclusion theorem) with
      | Some (left,_) -> List.exists (type_equal (type_of left))
          [c.value_type;c.shape_type;c.position_type;positions.slot_type.ty]
      | None -> false) assumptions in
    Tactics.rewrite_tac (aliases @ rules)) in
  let split datatype (goal : Tactics.goal) =
    match List.find_opt (fun variable -> type_equal (type_of variable) datatype.Datatype.ty) (free_variables goal.w) with
    | None -> Tactics.all_tac goal
    | Some variable -> Tactics.strip_assume_tac (Logic.specialise variable datatype.cases) goal in
  let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem))
      (term_support goal) (prepared.erasure.source.induct :: positions.paths.cases :: positions.slot_type.cases
        :: relator.equations @ rules @ List.map (fun (_,lemma) -> Lazy.force lemma) preservations
        @ List.map (fun (_,lemma) -> Lazy.force lemma) held) in
  let proof = Tactics.prove ~bound goal Tactics.(
    Datatype.induction_tactic prepared.erasure.source >> repeat conj_tac >> rewrite_tac relator.equations >>
    repeat (gen_tac <|> disch_then strip_assume_tac) >> children >> nested_children >> held_children >> reduce >>
    repeat conj_tac >> repeat gen_tac >> split positions.paths >> reduce >> split positions.slot_type >> reduce >>
    repeat (disch_then strip_assume_tac) >>
    assum_list (fun assumptions ->
        Iprover.iprover ~depth:(if nested = [] && held = [] then 3 else 5)
          (positions.paths.injective @ positions.slot_type.injective @ assumptions))) in
  Logic.generalise_list [relation;left;right] (Logic.specialise_list [left;relation;right] proof)

(* [⊢ ∀u u' R. (∀i t. contents u i t ⇒ P t) ⇒ (related (lift R) u u' =
   (map shape u = map shape u' ∧ ∀i rest x y. (∃t. contents u i t ∧
   contents t rest x) ∧ (∃t. contents u' i t ∧ contents t rest y) ⇒ R x
   y))], beta-normal, for
   [lift] a relation lift of the datatype from its live parameter to
   [target], [P] the predicate of {!relation_equivalence}'s induction,
   [u'] the nested argument at the datatype's instance at [target], and
   [related] its container's public relation lift. That lift relates two
   arguments of one shape whose values at each position [lift R]
   relates, which the induction hypothesis reads as equal shapes and
   contents related along each path; the stored values' equal shapes are
   the arguments' equal erasures. *)
let nested_equivalence prepared laws ~constant ~target predicate =
  let c = prepared.presentation and f = laws.container.presentation and nesting = laws.nesting in
  let lift = match nesting.relation with
    | Ok lift -> lift
    | Error reason -> Refusal.refuse ("recursive container: a nested argument's container has no public relation lift: " ^ reason) in
  let c' = Container_certificate.at_element c target in
  let f' = (Container.instantiate [c'.value_type,to_type_variable nesting.hole] nesting.container).presentation in
  let relation = make_variable ("R",make_function_type (c.parameter,make_function_type (target,prop_type))) in
  let u = make_variable ("u",f.value_type) and u' = make_variable ("u'",f'.value_type) in
  let i = make_variable ("i",f.position_type) and rest = make_variable ("rest",prepared.positions.paths.ty) in
  let x = make_variable ("x",c.parameter) and y = make_variable ("y",target) in
  let t = make_variable ("t",c.value_type) and t' = make_variable ("t'",c'.value_type) in
  let a = make_variable ("a",c.value_type) and b = make_variable ("b",c'.value_type) in
  let stored = right_side (conclusion (stored_hypothesis laws predicate u)) in
  let shape_of (presentation : Container.presentation) value = make_application (presentation.shape,value) in
  let image (presentation : Container.presentation) value =
    left_side (conclusion (normal (Logic.specialise_matching_list [presentation.shape;value] nesting.map_law))) in
  (* [⊢ l = r] from [⊢ l = m] and [⊢ m' = r], [m'] alike [m] once
     beta-normal. *)
  let chain first second = transitivity first
      (Conversion_proof.by_normal (make_equation (right_side (conclusion first),right_side (conclusion second))) second) in
  (* Equal erasures are arguments related by equal shapes. *)
  let sigma = make_variable ("σ",c.shape_type) and tau = make_variable ("τ",c.shape_type) in
  let equal = make_abstractions ([sigma;tau],make_equation (sigma,tau)) in
  let equality = Logic.specialise_matching_list [image c u;image c' u'] lift.related_equality in
  let left_law = normal (Logic.specialise_matching_list [equal;c.shape;u;image c' u'] lift.related_map_left) in
  let erased = make_abstractions ([a;tau],make_equation (shape_of c a,tau)) in
  let right_law = normal (Logic.specialise_matching_list [erased;c'.shape;u';u] lift.related_map_right) in
  let same_shape = make_abstractions ([a;b],make_equation (shape_of c a,shape_of c' b)) in
  let shapes_law = normal (Logic.specialise_matching_list [same_shape;u;u'] lift.related_law) in
  let shapes = List.fold_left chain (sym equality) [left_law;right_law;shapes_law] in
  (* What remains is first order, through the induction hypothesis. *)
  let lifted = make_application (constant,relation) in
  let unfolded = normal (Logic.specialise_matching_list [lifted;u;u'] lift.related_law) in
  let reads (outer : Container.presentation) value t (inner : Container.presentation) x = make_exists (t,make_conjunction (
    make_applications (outer.contents,[value;i;t]),make_applications (inner.contents,[t;rest;x]))) in
  let contents = make_iterated_forall ([i;rest;x;y],make_implication (
    make_conjunction (reads f u t c x,reads f' u' t' c' y),make_applications (relation,[x;y]))) in
  let reading = make_equation (right_side (conclusion unfolded),make_conjunction (right_side (conclusion shapes),contents)) in
  let opaque = laws.opaque @ List.filter (fun contents -> is_exists (snd (strip_abstractions contents))) [f'.contents] in
  let read = Container_proof.derive_law ~opaque [assumption stored] reading in
  let conjunction,_ = strip_applications (make_conjunction (right_side (conclusion shapes),contents)) in
  let erasures = apply_to_theorem (apply_to_term conjunction (sym shapes)) contents in
  Logic.generalise_list [u;u';relation] (Logic.discharge stored (transitivity unfolded (transitivity read erasures)))

let relation_equivalence prepared ~constant ~equations =
  let datatype = prepared.erasure.source and c = prepared.presentation and positions = prepared.positions in
  let relation_type,rest = destruct_function_type (type_of constant) in
  let value_type,rest = destruct_function_type rest in
  let other_type,_ = destruct_function_type rest in
  let target = match as_function_type relation_type with
    | Some (domain,range) when type_equal domain c.parameter -> fst (destruct_function_type range)
    | _ -> Refusal.refuse "recursive container: a relation lift must relate the live parameter" in
  if not (type_equal value_type c.value_type
          && type_equal other_type (substitute_types [target,to_type_variable c.parameter] c.value_type)) then
    Refusal.refuse "recursive container: a relation lift must relate the datatype to its instance at the relation's target";
  let left = make_variable ("left",c.value_type) and right = make_variable ("right",other_type) in
  let relation = make_variable ("R",relation_type) in
  let goal = make_iterated_forall ([left;relation;right],make_equation (
    make_applications (constant,[relation;left;right]),Container.related c relation left right)) in
  let rules = equations @ prepared.equations @ Datatype.distinct positions.paths @ positions.paths.injective
      @ Datatype.distinct positions.slot_type @ positions.slot_type.injective @ prepared.erasure.target.injective
      @ Datatype.distinct prepared.erasure.target @ datatype.injective @ Datatype.distinct datatype in
  let ss = Simp.addsimps Simp.basic_ss rules in
  let cases_at_target = instantiate_type_variables [target,to_type_variable c.parameter] datatype.cases in
  let cases (goal : Tactics.goal) =
    let arguments = snd (strip_applications (left_side goal.w)) in
    Tactics.strip_assume_tac (Logic.specialise (Internal_error.nth arguments 2) cases_at_target) goal in
  (* A nested argument's lift reads through its induction hypothesis
     ({!nested_equivalence}), and the contents of the values it stores,
     at the datatype and at its instance, through its readings. *)
  let nested = nested_laws prepared in
  let predicate = let value,body = destruct_forall goal in make_abstraction (value,body) in
  let retarget = [target,to_type_variable c.parameter] in
  let readings = List.concat_map (fun laws ->
    laws.readings @ List.map (instantiate_type_variables retarget) laws.readings) nested in
  let equivalences = List.map (fun laws -> laws,lazy (nested_equivalence prepared laws ~constant ~target predicate)) nested in
  (* A field holding the live parameter inside another type is related by
     its exact relation lift, and its erasures agree with its shapes. *)
  let held = List.map (fun (laws : contained) ->
    match laws.field.relation ~target with
    | Ok (_,law) -> laws,law,contained_shapes laws ~target
    | Error reason -> Refusal.refuse ("recursive container: a field's container has no exact relation lift: " ^ reason))
    (all_contained prepared) in
  (* Both stated at the fields of the goal: stated generally, a rewrite
     could instantiate them at a nested argument stored in the same
     container. *)
  let held_at variables relation = List.concat_map (fun ((laws : contained),law,shapes) ->
    let a_type,rest = destruct_function_type (snd (destruct_function_type (type_of laws.field.lifting))) in
    let fields ty = List.filter (fun variable -> type_equal (type_of variable) ty) variables in
    let b_type = substitute_types [target,to_type_variable laws.field.container.presentation.parameter] (fst (destruct_function_type rest)) in
    List.concat_map (fun a -> List.concat_map (fun b ->
      normal (Logic.specialise_list [a;b] shapes)
      :: Option.to_list (Option.map (fun relation -> normal (Logic.specialise_list [relation;a;b] law)) relation))
      (fields b_type)) (fields a_type)) held in
  let finish (goal : Tactics.goal) =
    let variables = free_variables goal.w in
    let relation = List.find_opt (fun variable -> type_equal (type_of variable) relation_type) variables in
    let facts = List.concat_map (fun (laws,u,stored) -> List.concat_map (fun (laws',lemma) ->
      if laws' != laws then [] else
      let lemma = Lazy.force lemma in
      let u',_ = destruct_forall (snd (destruct_forall (conclusion lemma))) in
      List.filter_map (fun u'' -> match relation with
        | Some relation when type_equal (type_of u'') (type_of u') ->
            Some (Container_proof.discharge_premise (Logic.specialise_list [u;u'';relation] lemma) stored)
        | _ -> None) variables) equivalences) (stored_arguments nested predicate goal) in
    let ss = Simp.addsimps ss (facts @ readings @ held_at variables relation) in
    Tactics.(Reasoner.auto ~ss [] >> Reasoner.force ~ss []) goal in
  let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem))
      (term_support goal) (datatype.induct :: datatype.cases :: rules @ readings
        @ List.concat_map (fun (_,law,shapes) -> [law;shapes]) held
        @ List.map (fun (_,lemma) -> Lazy.force lemma) equivalences) in
  (* Each constructor computes both sides with the induction hypotheses
     rewriting the children's lifts; what remains is first-order. *)
  let proof = Tactics.prove ~bound goal Tactics.(
    Datatype.induction_tactic datatype >> repeat conj_tac >> repeat (gen_tac <|> disch_then strip_assume_tac) >>
    cases >> assum_list (fun assumptions -> rewrite_tac assumptions) >> finish) in
  Logic.generalise_list [relation;left;right] (Logic.specialise_list [left;relation;right] proof)

let child_admissibility prepared =
  let c = prepared.presentation and positions = prepared.positions in
  let graph = make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type))) in
  let rules = prepared.equations @ Datatype.distinct positions.paths @ positions.paths.injective
      @ Datatype.distinct positions.slot_type in
  let normalize = Rewrite.rewrite_conversion rules in
  List.mapi (fun i (constructor : Datatype.constructor) ->
    let arguments = List.mapi (fun j -> function
      | Datatype.Field ty -> make_variable ("shape_argument" ^ string_of_int j,ty)
      | Datatype.Nested _ as kind -> make_variable ("shape_child" ^ string_of_int j,Datatype.argument_type c.shape_type kind)
      | Rec -> make_variable ("shape_child" ^ string_of_int j,c.shape_type)) constructor.arguments in
    let shape = make_applications (constructor.constant,arguments) in
    let condition = Container.admissible c shape graph in
    List.filter_map (fun (kind,slot,child) -> match kind,slot with
      | Datatype.Field _,_ | Datatype.Nested _,_ -> None
      | Rec,None -> assert false
      | Rec,Some slot ->
          let position = make_variable ("position",c.position_type) and element = make_variable ("element",c.parameter) in
          let nested = make_applications (positions.descend,[slot;position]) in
          let restricted = make_abstractions ([position;element],make_applications (graph,[nested;element])) in
          let expected = Container.admissible c child restricted in
          let point = Logic.specialise nested (assumption condition) in
          let proof = Logic.generalise position (conversion_rule normalize point) in
          let proof = equality_modus_ponens (sym (normalize expected)) (conversion_rule normalize proof) in
          Some (Logic.generalise_list (arguments @ [graph]) (Logic.discharge condition proof)))
      (List.map2 (fun (kind,slot) child -> kind,slot,child)
        (List.combine constructor.arguments (Internal_error.nth positions.slots i)) arguments)) prepared.erasure.target.constructors

module Make (D : Datatype.Package) (Unit : Unit_representation.S) = struct
  (* Each argument's field, if any, of [fields], given for each
     constructor, or not at all. *)
  let field_at fields i j = match fields with
    | [] -> None
    | fields -> Internal_error.nth (Internal_error.nth fields i) j

  let erase environment ~name ~parameter ?(fields=[]) (datatype : Datatype.t) = Environment.transaction environment (fun () ->
    if not (is_type_variable parameter && type_member parameter (type_variables datatype.ty)) then
      invalid_arg "recursive container: the live parameter must occur in the datatype";
    List.iteri (fun i (constructor : Datatype.constructor) ->
      List.iteri (fun j -> function
        | Datatype.Field ty when type_member parameter (type_variables ty) && not (type_equal parameter ty)
                                 && Option.is_none (field_at fields i j) ->
            Refusal.refuse "recursive container: a nested live field requires its own container certificate"
        | Nested nesting when type_member parameter (type_variables nesting.body) ->
            Refusal.refuse "recursive container: a nested argument's container holds the live parameter"
        | Field _ | Rec | Nested _ -> ()) constructor.arguments) datatype.constructors;
    let target = Datatype.instantiate [type_of Unit.unit_tm,to_type_variable parameter] datatype in
    let target_type = target.ty in
    (* A nested argument's fold result is its container's map of the
       erasure, stored in the container at the erased type; a field holding
       the live parameter inside another type is erased by its own map. *)
    let cases = List.mapi (fun i ((source : Datatype.constructor),(target : Datatype.constructor)) ->
      let arguments = List.mapi (fun i kind ->
        make_variable ("argument" ^ string_of_int i,Datatype.argument_type datatype.ty kind)) source.arguments in
      let recursive_results = List.filter_map (fun (i,kind) -> match kind with
        | Datatype.Rec | Nested _ -> Some (make_variable ("shape" ^ string_of_int i,Datatype.argument_type target_type kind))
        | Field _ -> None) (List.mapi (fun i kind -> i,kind) source.arguments) in
      let remaining = ref recursive_results in
      let fields = List.mapi (fun j (kind,argument) -> match kind with
        | Datatype.Field ty when type_equal ty parameter -> Unit.unit_tm
        | Field _ -> (match field_at fields i j with
            | Some field -> make_application (erasing ~unit:Unit.unit_tm field,argument)
            | None -> argument)
        | Rec | Nested _ -> let shape = Internal_error.head !remaining in remaining := Internal_error.tail !remaining; shape)
          (List.combine source.arguments arguments) in
      make_abstractions (arguments @ recursive_results,make_applications (target.constant,fields)))
        (List.combine datatype.constructors target.constructors) in
    let recursion = instantiate_type_variables [target.ty,to_type_variable datatype.result_ty] datatype.recursion in
    let unique = beta_rule (Logic.specialise_list cases recursion) in
    let equations = Environment.declare environment (fun signature ->
      new_specification signature (Ident.to_string name) unique) in
    let constant = make_constant (Environment.signature environment) (Ident.to_string name,[]) in
    {source=datatype;target;parameter;constant;equations})

  let positions environment ~name ?(fields=[]) erasure = Environment.transaction environment (fun () ->
    let generated role = Generated_name.internal role name in
    let slot_names = List.mapi (fun i (constructor : Datatype.constructor) ->
      List.mapi (fun j -> function
        | Datatype.Field ty when not (type_equal ty erasure.parameter) -> None
        | Field _ | Rec -> Some (generated ("slot_" ^ string_of_int i ^ "_" ^ string_of_int j))
        | Nested _ -> None)
        constructor.arguments) erasure.source.constructors in
    (* A field holding the live parameter inside another type has the
       positions of its container, each ending a path. *)
    let within_names = List.mapi (fun i (constructor : Datatype.constructor) ->
      List.mapi (fun j _ -> Option.map (fun (field : field) ->
          generated ("within_" ^ string_of_int i ^ "_" ^ string_of_int j),field.container.presentation.position_type)
          (field_at fields i j)) constructor.arguments) erasure.source.constructors in
    let withins = List.concat_map (List.filter_map Fun.id) within_names in
    let names = List.concat_map (List.filter_map Fun.id) slot_names in
    (* A nested argument's positions are its container's, each followed by
       a path in the value stored there. *)
    let into_names = List.mapi (fun i (constructor : Datatype.constructor) ->
      List.mapi (fun j -> function
        | Datatype.Nested (nesting : Datatype_registry.nesting) ->
            Some (generated ("into_" ^ string_of_int i ^ "_" ^ string_of_int j),nesting.container.presentation.position_type)
        | Field _ | Rec -> None) constructor.arguments) erasure.source.constructors in
    let intos = List.concat_map (List.filter_map Fun.id) into_names in
    if names = [] && intos = [] && withins = [] then Refusal.refuse "recursive container: no live or recursive field has a position";
    (* Without a live or recursive field, the one slot is never enabled. *)
    let slot_constructors = if names = [] then [generated "slot"] else names in
    let slot_type = Internal_error.head (D.define_types environment
        {Datatype_spec.parameters=[];
         sorts=[{name=generated "slots";
           constructors=List.map (fun name -> {Datatype_spec.name;arguments=[]}) slot_constructors}]}) in
    let slot_constant name =
      (List.find (fun (constructor : Datatype.constructor) -> constructor.name = name)
        slot_type.constructors).constant in
    let slots = List.map (List.map (Option.map slot_constant)) slot_names in
    let parameters = List.sort_uniq type_compare (List.concat_map (fun (_,ty) -> type_variables ty) (intos @ withins)) in
    let paths = Internal_error.head (D.define_types environment
        {Datatype_spec.parameters=List.map destruct_type_variable parameters;
         sorts=[{name=generated "paths";
           constructors=[{Datatype_spec.name=generated "here";arguments=[Field slot_type.ty]};
                         {name=generated "descend";arguments=[Field slot_type.ty;Rec 0]}]
                        @ List.map (fun (name,ty) -> {Datatype_spec.name;arguments=[Field ty;Rec 0]}) intos
                        @ List.map (fun (name,ty) -> {Datatype_spec.name;arguments=[Field ty]}) withins}]}) in
    let path_constant name =
      (List.find (fun (constructor : Datatype.constructor) -> constructor.name = name) paths.constructors).constant in
    {slot_type;paths;slots;here=(Internal_error.head paths.constructors).constant;
     descend=(Internal_error.nth paths.constructors 1).constant;
     into=List.map (List.map (Option.map (fun (name,_) -> path_constant name))) into_names;
     within=List.map (List.map (Option.map (fun (name,_) -> path_constant name))) within_names})

  let prepare environment ~name ~parameter ?(fields=[]) (datatype : Datatype.t) = Environment.transaction environment (fun () ->
    let generated role = Generated_name.internal role name in
    let erasure = erase environment ~name:(generated "shape") ~parameter ~fields datatype in
    let positions = positions environment ~name ~fields erasure in
    let contained = List.mapi (fun i (constructor : Datatype.constructor) ->
      List.mapi (fun j _ -> Option.map (contained ~unit_unique:Unit.unit_unique) (field_at fields i j))
        constructor.arguments) datatype.constructors in
    let position = make_variable ("position",positions.paths.ty) and element = make_variable ("element",parameter) in
    let rest = make_variable ("rest",positions.paths.ty) in
    let branches ~contents i arguments recursive_results =
      let constructor = Internal_error.nth erasure.source.constructors i in
      let slots = Internal_error.nth positions.slots i and intos = Internal_error.nth positions.into i in
      let recursive_results = ref recursive_results in
      (* A field holding the live parameter inside another type stores, or
         its erasure enables, what its container does at a position. *)
      let held j argument = Option.map (fun (laws : contained) ->
          let within = Internal_error.expected "the position" (Internal_error.nth (Internal_error.nth positions.within i) j) in
          let f = laws.field.container.presentation and g = laws.erased.presentation in
          let inner = make_variable ("inner",f.position_type) in
          let stored = if contents then make_applications (f.contents,[argument;inner;element])
            else let x = make_variable ("x",g.parameter) in make_exists (x,make_applications (g.contents,[argument;inner;x])) in
          let alternative = make_exists (inner,make_conjunction (make_equation (position,make_application (within,inner)),stored)) in
          right_side (conclusion (beta_normalise_conversion alternative)))
          (Internal_error.nth (Internal_error.nth contained i) j) in
      let alternatives = List.mapi (fun j (kind_into,argument) -> j,kind_into,argument)
          (List.combine (List.combine (List.combine constructor.arguments slots) intos) arguments) in
      (* A nested slot needs its target; the other combinations cannot arise. *)
      let alternatives = List.filter_map (fun (j,((kind,slot),into),argument) ->
        match held j argument with Some alternative -> Some alternative | None -> match kind,slot,into with
        | Datatype.Nested (nesting : Datatype_registry.nesting),_,Some into ->
            (* The graph of each value stored at a container position,
               read on along the rest of the path. *)
            let results = Internal_error.head !recursive_results in recursive_results := Internal_error.tail !recursive_results;
            let graph_type = make_function_type (positions.paths.ty,
                if contents then make_function_type (parameter,prop_type) else prop_type) in
            let f = Container.instantiate [graph_type,to_type_variable nesting.hole] nesting.container in
            let inner = make_variable ("inner",f.presentation.position_type) and graph = make_variable ("graph",graph_type) in
            let child = make_application (graph,rest) in
            let child = if contents then make_application (child,element) else child in
            Some (make_iterated_exists ([inner;rest],make_conjunction (
              make_equation (position,make_applications (into,[inner;rest])),
              make_exists (graph,make_conjunction (make_applications (f.presentation.contents,[results;inner;graph]),child)))))
        | Datatype.Nested _,_,None -> assert false
        | (Datatype.Field _ | Rec),_,_ -> match kind,slot with
        | Datatype.Field _,None -> None
        | Field _,Some slot ->
            let here = make_equation (position,make_application (positions.here,slot)) in
            Some (if contents then make_conjunction (here,make_equation (element,argument)) else here)
        | Rec,Some slot ->
            let recursive = Internal_error.head !recursive_results in recursive_results := Internal_error.tail !recursive_results;
            let child = make_application (recursive,rest) in
            let child = if contents then make_application (child,element) else child in
            Some (make_exists (rest,make_conjunction (
              make_equation (position,make_applications (positions.descend,[slot;rest])),child)))
        | Datatype.Nested _,_ | Rec,None -> assert false) alternatives in
      let body = if alternatives = [] then falsity_term else make_disjunctions alternatives in
      make_abstractions ((if contents then [position;element] else [position]),body) in
    let contents,contents_equations = define_fold environment ~name:(generated "contents") erasure.source
        ~result_type:(make_function_type (positions.paths.ty,make_function_type (parameter,prop_type))) (branches ~contents:true) in
    let enabled,enabled_equations = define_fold environment ~name:(generated "enabled") erasure.target
        ~result_type:(make_function_type (positions.paths.ty,prop_type)) (branches ~contents:false) in
    let presentation = {Container.parameter;value_type=erasure.source.ty;shape_type=erasure.target.ty;
      position_type=positions.paths.ty;shape=erasure.constant;contents;enabled} in
    let obligations = Container.prepare (Environment.signature environment) presentation in
    {erasure;positions;presentation;obligations;
     equations=[erasure.equations;contents_equations;enabled_equations];contained})

  let constructor_realisation_with prepared graph_equality =
    let c = prepared.presentation and positions = prepared.positions in
    let graph = make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type))) in
    let position = make_variable ("position",c.position_type) and element = make_variable ("element",c.parameter) in
    let nested = nested_laws prepared in
    let rules = prepared.equations @ Datatype.distinct positions.paths @ positions.paths.injective
        @ Datatype.distinct positions.slot_type @ List.concat_map (fun laws -> laws.readings) nested in
    List.mapi (fun i (constructor : Datatype.constructor) ->
      let shape_constructor = Internal_error.nth prepared.erasure.target.constructors i in
      let shape_arguments = List.mapi (fun j -> function
        | Datatype.Field ty -> make_variable ("shape_argument" ^ string_of_int j,ty)
        | Datatype.Nested _ as kind -> make_variable ("shape_child" ^ string_of_int j,Datatype.argument_type c.shape_type kind)
        | Rec -> make_variable ("shape_child" ^ string_of_int j,c.shape_type)) shape_constructor.arguments in
      let arguments = List.mapi (fun j -> function
        | Datatype.Field ty when Option.is_some (contained_argument prepared i j) -> make_variable ("field" ^ string_of_int j,ty)
        | Datatype.Field ty when not (type_equal ty c.parameter) -> Internal_error.nth shape_arguments j
        | Field ty -> make_variable ("element" ^ string_of_int j,ty)
        | Datatype.Nested _ as kind -> make_variable ("child" ^ string_of_int j,Datatype.argument_type c.value_type kind)
        | Rec -> make_variable ("child" ^ string_of_int j,c.value_type)) constructor.arguments in
      let candidate = make_applications (constructor.constant,arguments) in
      let shape = make_applications (shape_constructor.constant,shape_arguments) in
      (* A field erases to its shape's and stores along each path through
         its container's positions what the graph does. *)
      let held j (laws : contained) argument child_shape =
        let within = Internal_error.expected "the position" (Internal_error.nth (Internal_error.nth positions.within i) j) in
        let f = laws.field.container.presentation in
        let inner = make_variable ("inner",f.position_type) and x = make_variable ("x",c.parameter) in
        make_conjunction (make_equation (make_application (laws.erase,argument),child_shape),
          make_iterated_forall ([inner;x],make_equation (make_applications (f.contents,[argument;inner;x]),
            make_applications (graph,[make_application (within,inner);x])))) in
      let constraints = List.filter_map (fun (j,kind,slot,argument,child_shape) ->
        match contained_argument prepared i j with Some laws -> Some (held j laws argument child_shape) | None ->
        match kind,slot with
        | Datatype.Field _,None -> None
        | Field _,Some slot -> Some (make_applications (graph,[make_application (positions.here,slot);argument]))
        | Rec,Some slot ->
            let nested = make_applications (positions.descend,[slot;position]) in
            let restricted = make_abstractions ([position;element],make_applications (graph,[nested;element])) in
            Some (make_conjunction (make_equation (make_application (c.shape,argument),child_shape),
              make_equation (make_application (c.contents,argument),restricted)))
        | Datatype.Nested nesting,_ ->
            let laws = List.find (fun laws -> laws.nesting == nesting) nested in
            let into = Internal_error.expected "the position" (Internal_error.nth (Internal_error.nth positions.into i) j) in
            Some (nested_constraint prepared laws ~u:argument ~s:child_shape (fun inner rest x ->
              make_applications (graph,[make_applications (into,[inner;rest]);x])))
        | Rec,None -> assert false)
          (List.mapi (fun j kind -> j,kind,Internal_error.nth (Internal_error.nth positions.slots i) j,
            Internal_error.nth arguments j,Internal_error.nth shape_arguments j) constructor.arguments) in
      let premises = Container.admissible c shape graph :: constraints in
      let condition = make_conjunctions premises in
      let facts = Logic.conj_parts (List.length premises) (assumption condition) in
      let constraints = List.map normal (List.concat_map Logic.conjuncts (Internal_error.tail facts)) in
      let shape_equal_goal = make_equation (make_application (c.shape,candidate),shape) in
      let shape_equal = equality_modus_ponens (sym (Rewrite.rewrite_conversion (Unit.unit_unique :: constraints @ rules) shape_equal_goal)) Logic.truth in
      let inclusion_goal = make_iterated_forall ([position;element],make_implication (
        make_applications (c.contents,[candidate;position;element]),make_applications (graph,[position;element]))) in
      let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem))
          (term_support inclusion_goal) (constraints @ rules) in
      let inclusion = Tactics.prove ~bound (make_implication (condition,inclusion_goal)) Tactics.(
        disch_tac >> rewrite_tac (constraints @ rules) >> repeat (gen_tac <|> disch_then strip_assume_tac) >>
        assum_list (fun assumptions -> rewrite_tac assumptions >> Iprover.iprover ~depth:3 (constraints @ assumptions))) in
      let inclusion = Logic.modus_ponens inclusion (assumption condition) in
      let equal = Logic.modus_ponens (Logic.specialise_list [candidate;shape;graph] graph_equality)
          (Logic.conj shape_equal (Logic.conj (Internal_error.head facts) inclusion)) in
      let extra = List.filter (fun argument -> not (List.exists (term_equal argument) shape_arguments)) arguments in
      Logic.generalise_list (shape_arguments @ extra @ [graph])
        (Logic.discharge condition (Logic.conj shape_equal equal))) prepared.erasure.source.constructors

  let constructor_realisation prepared = constructor_realisation_with prepared (realisation_from_inclusion prepared)

  let constructor_existence_with prepared constructors =
    let c = prepared.presentation and positions = prepared.positions in
    let rules = prepared.equations @ Datatype.distinct positions.paths @ positions.paths.injective
        @ Datatype.distinct positions.slot_type in
    List.mapi (fun i law ->
      let constructor = Internal_error.nth prepared.erasure.source.constructors i in
      let variables,body = strip_forall (conclusion law) in
      let shape_arguments = List.take (List.length constructor.arguments) variables in
      let graph = Internal_error.head (List.rev variables) in
      let condition,property = destruct_implication body in
      let candidate = snd (destruct_application (left_side (fst (destruct_conjunction property)))) in
      let arguments = snd (strip_applications candidate) in
      let live = List.filter_map (fun (j,kind,slot,argument) ->
        if Option.is_some (contained_argument prepared i j) then Some (argument,None) else
        match kind,slot with
        | Datatype.Field _,None -> None
        | Field _,Some slot -> Some (argument,Some slot)
        | Rec,Some _ | Datatype.Nested _,_ -> Some (argument,None)
        | Rec,None -> assert false)
          (List.mapi (fun j ((kind,slot),argument) -> j,kind,slot,argument)
            (List.combine (List.combine constructor.arguments (Internal_error.nth positions.slots i)) arguments)) in
      let parts = List.map conclusion (Logic.conj_parts (1 + List.length live) (assumption condition)) in
      let root = Internal_error.head parts and constraints = Internal_error.tail parts in
      let constraints = List.combine live constraints in
      let children = List.filter_map (fun ((argument,slot),constraint_) ->
        match slot with Some _ -> None | None -> Some (make_exists (argument,constraint_))) constraints in
      let premise = make_conjunctions (root :: children) in
      let facts = Logic.conj_parts (1 + List.length children) (assumption premise) in
      let root_graph = Internal_error.head facts in
      let applied = Logic.modus_ponens (Logic.specialise_list variables law)
          (Logic.list_conj (root_graph :: List.map (fun (_,constraint_) -> assumption constraint_) constraints)) in
      let value = make_variable ("value",c.value_type) in
      let shape = right_side (fst (destruct_conjunction property)) in
      let property = make_conjunction (make_equation (make_application (c.shape,value),shape),make_equation (make_application (c.contents,value),graph)) in
      let existence = Logic.exists (make_exists (value,property)) candidate applied in
      let remaining = ref (Internal_error.tail facts) in
      let witnesses = List.map (fun ((argument,slot),_) ->
        let witness = match slot with
          | None -> let theorem = Internal_error.head !remaining in remaining := Internal_error.tail !remaining; theorem
          | Some slot ->
              let domain = Logic.left_conjunct (Logic.specialise (make_application (positions.here,slot)) root_graph) in
              let enabled = Rewrite.rewrite_conversion rules (right_side (conclusion domain)) in
              equality_modus_ponens (sym (transitivity domain enabled)) Logic.truth in
        argument,witness) constraints in
      let existence = List.fold_right (fun (argument,witness) theorem -> Logic.choose argument witness theorem)
          witnesses existence in
      Logic.generalise_list (shape_arguments @ [graph]) (Logic.discharge premise existence)) constructors

  let constructor_existence prepared = constructor_existence_with prepared (constructor_realisation prepared)

  (* Structural induction on shapes, as {!Container_constructor.inductive_existence}
     does, with a nested argument's value realised by {!nested_existence}
     from the induction hypothesis over the shapes it stores. *)
  let nested_inductive_existence prepared ~separating constructors nested =
    let c = prepared.presentation and positions = prepared.positions and shapes = prepared.erasure.target in
    let shape = make_variable ("shape",c.shape_type) and value = make_variable ("value",c.value_type) in
    let graph = make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type))) in
    let property = make_conjunction (make_equation (make_application (c.shape,value),shape),
      make_equation (make_application (c.contents,value),graph)) in
    let goal = make_iterated_forall ([shape;graph],make_implication (Container.admissible c shape graph,make_exists (value,property))) in
    let predicate = let shape,body = destruct_forall goal in make_abstraction (shape,body) in
    let realisations = List.map (fun laws -> laws,lazy (nested_existence prepared laws ~separating predicate)) nested in
    let fields = List.map (fun laws -> laws,lazy (contained_existence laws)) (all_contained prepared) in
    let children = child_admissibility prepared in
    let rules = prepared.equations @ Datatype.distinct positions.paths @ positions.paths.injective
        @ Datatype.distinct positions.slot_type @ List.map (fun laws -> laws.shape_reading) nested in
    let normalize = Conversion_proof.beta_eta in
    let normalized term = right_side (conclusion (normalize term)) in
    let matches expected theorem = alpha_equal (normalized expected) (normalized (conclusion theorem)) in
    let transport = Conversion_proof.by_conversion normalize in
    let finish (goal : Tactics.goal) =
      let _,property = destruct_exists goal.w in
      let shape = right_side (fst (destruct_conjunction property)) and graph = right_side (snd (destruct_conjunction property)) in
      let constructor,arguments = strip_applications shape in
      let index = List.find_index (fun (candidate : Datatype.constructor) -> term_equal constructor candidate.constant)
          shapes.constructors |> Internal_error.expected "the constructor's position" in
      let metadata = Internal_error.nth shapes.constructors index in
      let applied = Logic.specialise_list (arguments @ [graph]) (Internal_error.nth constructors index) in
      let premise,_ = destruct_implication (conclusion applied) in
      let kinds = List.filter_map (fun (j,kind) ->
        if Option.is_some (contained_argument prepared index j) then Some (j,kind) else
        match kind with
        | Datatype.Rec | Nested _ -> Some (j,kind)
        | Field _ -> None) (List.mapi (fun j kind -> j,kind) metadata.arguments) in
      let expected = List.map conclusion (Logic.conj_parts (1 + List.length kinds) (assumption premise)) in
      let assumptions = List.map snd goal.asl in
      let root = List.find (matches (Internal_error.head expected)) assumptions in
      let restrictions = ref (Internal_error.nth children index) in
      let proofs = List.map2 (fun (j,kind) expected -> match kind with
        | Datatype.Rec ->
            let restriction = Internal_error.head !restrictions in restrictions := Internal_error.tail !restrictions;
            let domain = Logic.modus_ponens (Logic.specialise_list (arguments @ [graph]) restriction) root in
            let _,property = destruct_exists expected in
            let restricted = right_side (snd (destruct_conjunction property)) in
            let child = List.find_map (fun theorem -> try
              let specialized = Logic.specialise restricted theorem in
              let condition,_ = destruct_implication (conclusion specialized) in
              if matches condition domain then Some (Logic.modus_ponens specialized (transport condition domain)) else None
              with Refusal.Refused _ -> None) assumptions |> Internal_error.expected "the matching fact" in
            transport expected child
        | Nested _ ->
            (* The shapes' nesting is an instance of the source's. *)
            let source = Internal_error.nth (Internal_error.nth prepared.erasure.source.constructors index).arguments j in
            let laws,lemma = List.find (fun (laws,_) -> match source with
              | Datatype.Nested nesting -> laws.nesting == nesting
              | Field _ | Rec -> false) realisations in
            let s = Internal_error.nth arguments j and into = Internal_error.expected "the position" (Internal_error.nth (Internal_error.nth positions.into index) j) in
            let inner = make_variable ("inner",laws.container.presentation.position_type) in
            let rest = make_variable ("rest",positions.paths.ty) and x = make_variable ("x",c.parameter) in
            let read = make_abstractions ([inner;rest;x],make_applications (graph,[make_applications (into,[inner;rest]);x])) in
            let lemma = normal (Logic.specialise_list [s;read] (Lazy.force lemma)) in
            let _,rest_ = destruct_implication (conclusion lemma) in
            let admissible,_ = destruct_implication rest_ in
            let every = normal (Logic.specialise_list [predicate;s] laws.shape_every) in
            let induction = Internal_error.expected "the assumption" (assumed assumptions (left_side (conclusion every))) in
            let point = Rewrite.rewrite_rule rules (normal (Logic.specialise (make_applications (into,[inner;rest]))
                (transport (Container.admissible c shape graph) root))) in
            let restricted = Container_proof.derive [Logic.generalise_list [inner;rest] point] admissible in
            transport expected (Logic.modus_ponens (Logic.modus_ponens lemma
              (equality_modus_ponens every induction)) restricted)
        | Field _ ->
            (* A field is realised at the graph read along the paths
               through its container's positions, which its erasure
               enables. *)
            let laws = Internal_error.expected "the field" (contained_argument prepared index j) in
            let s = Internal_error.nth arguments j in
            let within = Internal_error.expected "the position" (Internal_error.nth (Internal_error.nth positions.within index) j) in
            let inner = make_variable ("inner",laws.field.container.presentation.position_type) in
            let y = make_variable ("y",c.parameter) in
            let read = make_abstractions ([inner;y],make_applications (graph,[make_application (within,inner);y])) in
            let lemma = normal (Logic.specialise_list [s;read] (Lazy.force (List.assq laws fields))) in
            let premise,_ = destruct_implication (conclusion lemma) in
            let point = Rewrite.rewrite_rule rules (normal (Logic.specialise (make_application (within,inner))
                (transport (Container.admissible c shape graph) root))) in
            let premise = Container_proof.derive [Logic.generalise inner point] premise in
            transport expected (Logic.modus_ponens lemma premise)) kinds (Internal_error.tail expected) in
      let proof = Logic.modus_ponens applied (Logic.list_conj (transport (Internal_error.head expected) root :: proofs)) in
      Tactics.accept_tac (transport goal.w proof) goal in
    let facts = shapes.induct :: separating :: constructors @ List.concat children @ rules
        @ List.map (fun laws -> laws.shape_every) nested in
    let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem)) (term_support goal) facts in
    Tactics.prove ~bound goal Tactics.(Datatype.induction_tactic shapes >> repeat conj_tac >>
      repeat (gen_tac <|> disch_then strip_assume_tac) >> finish)

  let existence_with prepared ~separating constructors =
    match nested_laws prepared,all_contained prepared with
    | [],[] -> Container_constructor.inductive_existence prepared.presentation ~shapes:prepared.erasure.target
                 ~constructors ~children:(child_admissibility prepared)
    | nested,_ -> nested_inductive_existence prepared ~separating constructors nested

  let existence prepared = existence_with prepared ~separating:(separating prepared) (constructor_existence prepared)

  let certify signature prepared =
    let admissibility = admissibility prepared in
    let graph_equality = Container.realisation_from_inclusion prepared.presentation admissibility in
    let constructors = constructor_realisation_with prepared graph_equality in
    let constructors = constructor_existence_with prepared constructors in
    let separating = separating prepared in
    let existence = existence_with prepared ~separating constructors in
    let representation = Container.representation_from_existence prepared.presentation ~existence ~separating in
    Container.certify signature prepared.obligations admissibility representation

  let relator environment ~name prepared = Environment.transaction environment (fun () ->
    let c = prepared.presentation in
    let relation = make_variable ("R",make_function_type (c.parameter,make_function_type (c.parameter,prop_type))) in
    let right = make_variable ("right",c.value_type) in
    let predicate_type = make_function_type (c.value_type,prop_type) in
    (* A nested argument's children are related by its container's public
       relation lift, between the predicates folded for them, stored at
       the hole, and the values stored at the target. *)
    let nested_related (nesting : Datatype_registry.nesting) = match nesting.relation with
      | Ok lift -> instantiate [predicate_type,to_type_variable nesting.hole;c.value_type,to_type_variable nesting.target] lift.related
      | Error reason -> Refusal.refuse ("recursive container: a nested argument's container has no public relation lift: " ^ reason) in
    let make_case i arguments recursive_results =
      let constructor = Internal_error.nth prepared.erasure.source.constructors i in
      let recursive_results = ref recursive_results in
      let fields = List.mapi (fun j (kind,argument) ->
        match contained_argument prepared i j with
        | Some (laws : contained) ->
            (* A field holding the live parameter inside another type is
               related by its own relation lift. *)
            let other = make_variable ("right_field" ^ string_of_int j,type_of argument) in
            other,Some (make_applications (laws.field.lifting,[relation;argument;other]))
        | None -> match kind with
        | Datatype.Field ty when not (type_equal ty c.parameter) -> argument,None
        | Field ty ->
            let other = make_variable ("right_field" ^ string_of_int j,ty) in
            other,Some (make_applications (relation,[argument;other]))
        | Datatype.Nested nesting as kind ->
            let other = make_variable ("right_child" ^ string_of_int j,Datatype.argument_type c.value_type kind) in
            let predicates = Internal_error.head !recursive_results in recursive_results := Internal_error.tail !recursive_results;
            let p = make_variable ("p",predicate_type) and v = make_variable ("v",c.value_type) in
            let holds = make_abstractions ([p;v],make_application (p,v)) in
            other,Some (make_applications (nested_related nesting,[holds;predicates;other]))
        | Rec ->
            let other = make_variable ("right_child" ^ string_of_int j,c.value_type) in
            let predicate = Internal_error.head !recursive_results in recursive_results := Internal_error.tail !recursive_results;
            other,Some (make_application (predicate,other))) (List.combine constructor.arguments arguments) in
      let candidate = make_applications (constructor.constant,List.map fst fields) in
      let related = make_conjunctions (make_equation (right,candidate) :: List.filter_map snd fields) in
      let variables = List.filter_map (fun (value,condition) -> Option.map (fun _ -> value) condition) fields in
      make_abstraction (right,make_iterated_exists (variables,related)) in
    let constant,equations = define_fold ~parameters:[relation] environment ~name prepared.erasure.source
        ~result_type:(make_function_type (c.value_type,prop_type)) make_case in
    let equations = Logic.conj_parts (List.length prepared.erasure.source.constructors) (Logic.specialise relation equations) in
    (* [related holds (map (constant R) u) other] is [related (constant R)
       u other], by the lift's law for a map on the left. *)
    let unfold (nesting : Datatype_registry.nesting) argument other =
      let lift = Internal_error.expected "the relation lift" (Result.to_option nesting.relation) in
      let p = make_variable ("p",predicate_type) and v = make_variable ("v",c.value_type) in
      let holds = make_abstractions ([p;v],make_application (p,v)) in
      let law = normal (Logic.specialise_matching_list [holds;make_application (constant,relation);argument;other] lift.related_map_left) in
      Logic.generalise other
        (transitivity law (then_conversion beta_normalise_conversion Matching.eta_conversion (right_side (conclusion law)))) in
    let equations = List.map2 (fun (constructor : Datatype.constructor) theorem ->
      let arguments = List.mapi (fun i -> function
        | Datatype.Field ty -> make_variable ("argument" ^ string_of_int i,ty)
        | Datatype.Nested _ as kind -> make_variable ("child" ^ string_of_int i,Datatype.argument_type c.value_type kind)
        | Rec -> make_variable ("child" ^ string_of_int i,c.value_type)) constructor.arguments in
      let unfolded = List.filter_map (fun (j,kind,argument) -> match kind with
        | Datatype.Nested nesting ->
            let other = make_variable ("right_child" ^ string_of_int j,Datatype.argument_type c.value_type kind) in
            Some (unfold nesting argument other)
        | Field _ | Rec -> None) (List.mapi (fun j (kind,argument) -> j,kind,argument) (List.combine constructor.arguments arguments)) in
      let equation = beta_rule (apply_to_theorem (Logic.specialise_list arguments theorem) right) in
      Logic.generalise_list (relation :: arguments @ [right]) (Rewrite.pure_rewrite_rule unfolded equation))
        prepared.erasure.source.constructors equations in
    {constant;equations})
end
