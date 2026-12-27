[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

type t = {
  container : Container.t;
  mapping : Container_map.t;
  map_equations : thm list;
  unfold_rules : thm list;
  rules : thm list;
  observation_rules : thm list;
  lifting : term;
  preserves : thm;
  components : t list;
  constructors : term list;
  every : term;
  every_law : thm;
  member : term;
  member_law : thm;
  every_rules : thm list;
  relation : (term * thm, string) result Deferred.t;
}

(* The layer of a registered interface, rebuilt at a value type and live
   parameter ({!Make.registered}). *)
type Environment.reconstruction += Registered_layer of { value_type : simple_type; parameter : simple_type; layer : t }

(* The layer at other names of its type variables, [substitution] sending
   each to a variable: every operation and law at the renamed types. *)
let rec rename substitution (layer : t) : t =
  let term = instantiate substitution and theorem = instantiate_type_variables substitution in
  {container=Container.instantiate substitution layer.container;
   mapping=Container_map.instantiate substitution layer.mapping;
   map_equations=List.map theorem layer.map_equations;unfold_rules=List.map theorem layer.unfold_rules;
   rules=List.map theorem layer.rules;observation_rules=List.map theorem layer.observation_rules;
   lifting=term layer.lifting;preserves=theorem layer.preserves;components=List.map (rename substitution) layer.components;
   constructors=List.map term layer.constructors;every=term layer.every;every_law=theorem layer.every_law;
   member=term layer.member;member_law=theorem layer.member_law;every_rules=List.map theorem layer.every_rules;
   relation=Deferred.defer (fun () -> Result.map (fun (relation,law) -> term relation,theorem law) (Deferred.force layer.relation))}

(* The type variables a layer mentions, in the types of its operations and
   in its laws. *)
let rec layer_type_variables (layer : t) =
  let c = layer.container.presentation in
  let terms = [c.shape;c.contents;c.enabled;layer.mapping.constant;layer.lifting;layer.every;layer.member] @ layer.constructors in
  let theorems = [layer.container.admissibility;layer.container.representation;layer.mapping.computation;layer.preserves;
                  layer.every_law;layer.member_law] @ layer.map_equations @ layer.unfold_rules @ layer.rules
                 @ layer.observation_rules @ layer.every_rules in
  List.concat [[c.parameter;c.value_type;c.shape_type;c.position_type;layer.mapping.target_parameter];
               List.concat_map term_type_variables (terms @ List.map conclusion theorems);
               List.concat_map layer_type_variables layer.components]

(* The renaming of the type variables of [layer], a layer of [known] at the
   parameter [live], that makes it a layer of [value_type] at [parameter]:
   each variable of [known] goes to a distinct variable that the layer
   mentions only if the renaming moves it too. *)
let renaming ~known ~live ~value_type ~parameter (layer : t) =
  match type_match_opt known value_type [] with
  | None -> None
  | Some substitution ->
      let images = List.map fst substitution in
      let domain = List.map (fun (_,(variable : type_variable)) -> (variable :> simple_type)) substitution in
      let mentioned = lazy (layer_type_variables layer) in
      if List.for_all is_type_variable images
         && List.length (List.sort_uniq type_compare images) = List.length images
         && type_equal (substitute_types substitution live) parameter
         && List.for_all (fun image -> type_member image domain || not (type_member image (Lazy.force mentioned))) images
      then Some substitution else None

type aggregate = {
  container : Container.t;
  mapping : Container_map.t;
  equations : thm list;
  related_equations : thm list;
  member_equations : thm list;
  tuple_equations : thm list;
}

(* Public membership and every forms. Each layer states its member form
   against Container.member and relates its every form to the member form by
   one of the schemas below, which are proved once over opaque operations and
   instantiated at the layer's own terms. *)
let normal term = right_side (conclusion (beta_normalise_conversion term))

let predicate_type ty = make_function_type (ty,prop_type)

let member_statement (c : Container.presentation) member =
  let y = make_variable ("y",c.parameter) and value = make_variable ("value",c.value_type) in
  make_iterated_forall ([y;value],make_equation (make_applications (member,[y;value]),Container.member c y value))

let every_statement (c : Container.presentation) every =
  let predicate = make_variable ("P",predicate_type c.parameter) and value = make_variable ("value",c.value_type) in
  make_iterated_forall ([predicate;value],make_equation (make_applications (every,[predicate;value]),
    Container.every c predicate value))

(* [∀P value. every P value = ∀y. member y value ⇒ P y]. *)
let every_member_statement every member =
  let element,rest = destruct_function_type (type_of member) in
  let value_type,_ = destruct_function_type rest in
  let predicate = make_variable ("P",predicate_type element) and value = make_variable ("value",value_type) in
  let y = make_variable ("y",element) in
  make_iterated_forall ([predicate;value],make_equation (make_applications (every,[predicate;value]),
    make_forall (y,make_implication (make_applications (member,[y;value]),make_application (predicate,y)))))

let every_variable name element value =
  make_variable (name,make_function_type (predicate_type element,make_function_type (value,prop_type)))
let member_variable name element value =
  make_variable (name,make_function_type (element,make_function_type (value,prop_type)))

(* [⊢ ∀variables. premises ⇒ ∀bound. conclusion], from a proof of the
   conclusion under the premises. *)
let schema variables premises bound proof =
  generalise_list variables (List.fold_right discharge premises (generalise_list bound proof))

let instantiate_schema schema terms facts =
  List.fold_left Container_proof.discharge_premise (specialise_matching_list terms (Deferred.force schema)) facts

let opaque_membership () =
  let c = Container.generic in
  let every = every_variable "every" c.parameter c.value_type and member = member_variable "member" c.parameter c.value_type in
  c,every,member,make_variable ("P",predicate_type c.parameter),make_variable ("value",c.value_type)

(* [(∀position x. contents value position x ⇒ P x) = (∀y. member y value ⇒ P y)]
   under the assumed member law. *)
let members_bridge (c : Container.presentation) member predicate value =
  let law = assumption (member_statement c member) in
  let at y = specialise_list [y;value] law in
  let y = make_variable ("y",c.parameter) in
  let semantic = Container.every c predicate value in
  let present = make_applications (member,[y;value]) in
  let members = make_forall (y,make_implication (present,make_application (predicate,y))) in
  let stored = equality_modus_ponens (at y) (assumption present) in
  let position,body = destruct_exists (conclusion stored) in
  let held = modus_ponens (specialise_list [position;y] (assumption semantic)) (assumption body) in
  let forward = discharge semantic (generalise y (discharge present (choose position stored held))) in
  let position = make_variable ("position",c.position_type) and x = make_variable ("x",c.parameter) in
  let stored = make_applications (c.contents,[value;position;x]) in
  let member_at = equality_modus_ponens (sym (at x)) (exists (right_side (conclusion (at x))) position (assumption stored)) in
  let backward = discharge members (generalise_list [position;x]
      (discharge stored (modus_ponens (specialise x (assumption members)) member_at))) in
  implication_antisymmetry_rule forward backward

let every_from_members = Deferred.defer (fun () ->
  let c,every,member,predicate,value = opaque_membership () in
  let members = every_member_statement every member in
  schema [every;member;c.contents] [member_statement c member;members] [predicate;value]
    (transitivity (specialise_list [predicate;value] (assumption members))
       (sym (members_bridge c member predicate value))))

let members_from_every = Deferred.defer (fun () ->
  let c,every,member,predicate,value = opaque_membership () in
  let semantic = every_statement c every in
  schema [every;member;c.contents] [member_statement c member;semantic] [predicate;value]
    (transitivity (specialise_list [predicate;value] (assumption semantic)) (members_bridge c member predicate value)))

let schema_type name = make_type_variable ("membership_" ^ name)

let function_every = Deferred.defer (fun () ->
  let element = schema_type "element" and value = schema_type "value" and index = schema_type "index" in
  let every = every_variable "every" element value and member = member_variable "member" element value in
  let predicate = make_variable ("P",predicate_type element) and g = make_variable ("g",make_function_type (index,value)) in
  let i = make_variable ("i",index) and y = make_variable ("y",element) in
  let members = every_member_statement every member in
  let at = specialise_list [predicate;make_application (g,i)] (assumption members) in
  let all = make_forall (i,make_applications (every,[predicate;make_application (g,i)])) in
  let found = make_applications (member,[y;make_application (g,i)]) in
  let some = make_exists (i,found) in
  let pointwise = equality_modus_ponens at (specialise i (assumption all)) in
  let held = modus_ponens (specialise y pointwise) (assumption found) in
  let forward = discharge all (generalise y (discharge some (choose i (assumption some) held))) in
  let stored = make_forall (y,make_implication (some,make_application (predicate,y))) in
  let held = modus_ponens (specialise y (assumption stored)) (exists some i (assumption found)) in
  let backward = discharge stored (generalise i (equality_modus_ponens (sym at) (generalise y (discharge found held)))) in
  schema [every;member;g] [members] [predicate] (implication_antisymmetry_rule forward backward))

let product_every = Deferred.defer (fun () ->
  let element = schema_type "element" and left = schema_type "left" and right = schema_type "right" in
  let left_every = every_variable "left_every" element left and left_member = member_variable "left_member" element left in
  let right_every = every_variable "right_every" element right and right_member = member_variable "right_member" element right in
  let predicate = make_variable ("P",predicate_type element) and y = make_variable ("y",element) in
  let a = make_variable ("a",left) and b = make_variable ("b",right) in
  let left_members = every_member_statement left_every left_member
  and right_members = every_member_statement right_every right_member in
  let left_at = specialise_list [predicate;a] (assumption left_members)
  and right_at = specialise_list [predicate;b] (assumption right_members) in
  let both = make_conjunction (make_applications (left_every,[predicate;a]),make_applications (right_every,[predicate;b])) in
  let in_left = make_applications (left_member,[y;a]) and in_right = make_applications (right_member,[y;b]) in
  let either = make_disjunction (in_left,in_right) in
  let lefts = equality_modus_ponens left_at (left_conjunct (assumption both))
  and rights = equality_modus_ponens right_at (right_conjunct (assumption both)) in
  let held = disj_cases (assumption either) (modus_ponens (specialise y lefts) (assumption in_left))
      (modus_ponens (specialise y rights) (assumption in_right)) in
  let forward = discharge both (generalise y (discharge either held)) in
  let stored = make_forall (y,make_implication (either,make_application (predicate,y))) in
  let side law present inject = equality_modus_ponens (sym law)
      (generalise y (discharge present (modus_ponens (specialise y (assumption stored)) (inject (assumption present))))) in
  let backward = discharge stored (conj (side left_at in_left (fun theorem -> left_disjunction theorem in_right))
      (side right_at in_right (right_disjunction in_left))) in
  schema [left_every;left_member;right_every;right_member] [left_members;right_members] [predicate;a;b]
    (implication_antisymmetry_rule forward backward))

let composition_every = Deferred.defer (fun () ->
  let element = schema_type "element" and nested = schema_type "nested" and value = schema_type "value" in
  let outer_every = every_variable "outer_every" nested value and outer_member = member_variable "outer_member" nested value in
  let inner_every = every_variable "inner_every" element nested and inner_member = member_variable "inner_member" element nested in
  let predicate = make_variable ("P",predicate_type element) and v = make_variable ("value",value) in
  let y = make_variable ("y",element) and z = make_variable ("nested",nested) in
  let outer_members = every_member_statement outer_every outer_member
  and inner_members = every_member_statement inner_every inner_member in
  let inner_holds = make_application (inner_every,predicate) in
  let outer_at = specialise_list [inner_holds;v] (assumption outer_members)
  and inner_at = specialise_list [predicate;z] (assumption inner_members) in
  let in_outer = make_applications (outer_member,[z;v]) and in_inner = make_applications (inner_member,[y;z]) in
  let fibre = make_exists (z,make_conjunction (in_outer,in_inner)) in
  let holds = make_applications (outer_every,[inner_holds;v]) in
  let pair = make_conjunction (in_outer,in_inner) in
  let outer_all = equality_modus_ponens outer_at (assumption holds) in
  let inner_all = equality_modus_ponens inner_at (modus_ponens (specialise z outer_all) (left_conjunct (assumption pair))) in
  let held = modus_ponens (specialise y inner_all) (right_conjunct (assumption pair)) in
  let forward = discharge holds (generalise y (discharge fibre (choose z (assumption fibre) held))) in
  let stored = make_forall (y,make_implication (fibre,make_application (predicate,y))) in
  let held = modus_ponens (specialise y (assumption stored)) (exists fibre z (conj (assumption in_outer) (assumption in_inner))) in
  let inner_all = equality_modus_ponens (sym inner_at) (generalise y (discharge in_inner held)) in
  let backward = discharge stored (equality_modus_ponens (sym outer_at) (generalise z (discharge in_outer inner_all))) in
  schema [outer_every;outer_member;inner_every;inner_member] [outer_members;inner_members] [predicate;v]
    (implication_antisymmetry_rule forward backward))

(* The every law from the member law and the every form's statement in terms
   of the member form. *)
let membership (container : Container.t) ~member ~member_law ~every ~every_member ~every_rules =
  let c = container.presentation in
  let every_law = Conversion_proof.by_normal (every_statement c every)
      (instantiate_schema every_from_members [every;member;c.contents] [member_law;every_member]) in
  every,every_law,member,member_law,every_rules

let every_member_at (container : Container.t) ~every ~member ~member_law ~every_law =
  let c = container.presentation in
  Conversion_proof.by_normal (every_member_statement every member)
    (instantiate_schema members_from_every [every;member;c.contents] [member_law;every_law])

let every_member (layer : t) =
  every_member_at layer.container ~every:layer.every ~member:layer.member ~member_law:layer.member_law
    ~every_law:layer.every_law

(* [⊢ ∀y value. member y value = Container.member c y value] from a
   container equation [⊢ ∀y value. Container.member c y value = form]. *)
let member_law_from (container : Container.t) member equation =
  let c = container.presentation in
  let y = make_variable ("y",c.parameter) and value = make_variable ("value",c.value_type) in
  Conversion_proof.by_normal (member_statement c member)
    (generalise_list [y;value] (sym (specialise_list [y;value] equation)))

(* Join two equations whose middle terms agree up to beta and eta conversion. *)
let chain first second =
  transitivity first (Conversion_proof.by_normal
    (make_equation (right_side (conclusion first),right_side (conclusion second))) second)

(* {2 Exact relation lifts}

   A layer's relation lift from its live parameter to its map's target
   parameter, stated against Container.related: [relation R left right =
   Container.related c R left right]. *)

let relation_statement (container : Container.t) ~target relation =
  let c = container.presentation in
  let r = make_variable ("R",make_function_type (c.parameter,make_function_type (target,prop_type))) in
  let left = make_variable ("left",c.value_type)
  and right = make_variable ("right",substitute_types [target,to_type_variable c.parameter] c.value_type) in
  make_iterated_forall ([r;left;right],make_equation (make_applications (relation,[r;left;right]),
    Container.related c r left right))

(* The relation [λR left right. form] and its law, from a container
   equation [⊢ ∀R left right. Container.related c R left right = form'] and
   a proof [agree] of [form = form'] at the equation's variables, both up to
   beta conversion. *)
let relation_from (container : Container.t) ~target equation agree =
  let variables,body = strip_forall (conclusion equation) in
  let form = left_side (conclusion agree) in
  let relation = normal (make_abstractions (variables,form)) in
  let chained = transitivity agree (Conversion_proof.by_normal (make_equation (right_side (conclusion agree),left_side body))
      (sym (specialise_list variables equation))) in
  relation,Conversion_proof.by_normal (relation_statement container ~target relation) (generalise_list variables chained)

(* A component layer's relation at another target type variable. *)
let relation_at (layer : t) ~target = Result.map (fun (relation,law) ->
    let retarget = [target,to_type_variable layer.mapping.target_parameter] in
    instantiate retarget relation,instantiate_type_variables retarget law) (Deferred.force layer.relation)

(* [⊢ ∀R S left right. (∀x y. R x y ⇒ S x y) ⇒ lifting R left right ⇒
   lifting S left right] for a layer whose relation lift is exact: the lift
   implies the container's relation, which strengthens with the relation
   and then implies the exact lift, the layer's own. [None] for a layer
   with no exact lift, or whose exact lift is another term. *)
let lifting_monotone (layer : t) =
  let c = layer.container.presentation in
  match relation_at layer ~target:c.parameter with
  | Error _ -> None
  | Ok (_,law) ->
      let relation_type = make_function_type (c.parameter,make_function_type (c.parameter,prop_type)) in
      let r = make_variable ("R",relation_type) and s = make_variable ("S",relation_type) in
      let left = make_variable ("left",c.value_type) and right = make_variable ("right",c.value_type) in
      let x = make_variable ("x",c.parameter) and y = make_variable ("y",c.parameter) in
      let stronger = make_iterated_forall ([x;y],make_implication (make_applications (r,[x;y]),make_applications (s,[x;y]))) in
      let lifted relation = make_applications (layer.lifting,[relation;left;right]) in
      let statement = make_iterated_forall ([r;s;left;right],
          make_implication (stronger,make_implication (lifted r,lifted s))) in
      match Container_proof.derive [layer.preserves;Container.related_mono c;law] statement with
      | monotone -> Some monotone
      | exception Refusal.Refused _ -> None

(* Layers without a public form yet state membership semantically. *)
let semantic (container : Container.t) =
  let c = container.presentation in
  let y = make_variable ("y",c.parameter) and value = make_variable ("value",c.value_type) in
  let predicate = make_variable ("P",predicate_type c.parameter) in
  let member = normal (make_abstractions ([y;value],Container.member c y value))
  and every = normal (make_abstractions ([predicate;value],Container.every c predicate value)) in
  let member_law = Conversion_proof.by_normal (member_statement c member)
      (generalise_list [y;value] (reflexive (Container.member c y value)))
  and every_law = Conversion_proof.by_normal (every_statement c every)
      (generalise_list [predicate;value] (reflexive (Container.every c predicate value))) in
  every,every_law,member,member_law,[]

let identity_membership ~unit (container : Container.t) =
  let c = container.presentation in
  let y = make_variable ("y",c.parameter) and value = make_variable ("value",c.value_type) in
  let predicate = make_variable ("P",predicate_type c.parameter) in
  let member = make_abstractions ([y;value],make_equation (y,value))
  and every = make_abstractions ([predicate;value],make_application (predicate,value)) in
  let holds = make_application (predicate,value) and equal = make_equation (y,value) in
  let universal = make_forall (y,make_implication (equal,make_application (predicate,y))) in
  let moved = equality_modus_ponens (sym (apply_to_term predicate (assumption equal))) (assumption holds) in
  let forward = discharge holds (generalise y (discharge equal moved)) in
  let backward = discharge universal (modus_ponens (specialise value (assumption universal)) (reflexive value)) in
  let every_member = Conversion_proof.by_normal (every_member_statement every member)
      (generalise_list [predicate;value] (implication_antisymmetry_rule forward backward)) in
  membership container ~member ~member_law:(member_law_from container member (Container.identity_member ~unit container))
    ~every ~every_member ~every_rules:[]

let constant_membership (container : Container.t) =
  let c = container.presentation in
  let y = make_variable ("y",c.parameter) and value = make_variable ("value",c.value_type) in
  let predicate = make_variable ("P",predicate_type c.parameter) in
  let member = make_abstractions ([y;value],falsity_term)
  and every = make_abstractions ([predicate;value],truth_term) in
  let universal = make_forall (y,make_implication (falsity_term,make_application (predicate,y))) in
  let forward = discharge truth_term (generalise y (discharge falsity_term
      (contradiction (make_application (predicate,y)) (assumption falsity_term)))) in
  let every_member = Conversion_proof.by_normal (every_member_statement every member)
      (generalise_list [predicate;value] (implication_antisymmetry_rule forward (discharge universal truth))) in
  membership container ~member ~member_law:(member_law_from container member (Container.constant_member container))
    ~every ~every_member ~every_rules:[]

(* A finite datatype layer states membership by its eliminator: a
   constructor's branch holds of exactly its live fields. *)
let datatype_membership (layer : Container_datatype.prepared) (container : Container.t) =
  let eliminator = layer.datatype.eliminator in
  let datatype = layer.datatype and c = container.presentation in
  let y = make_variable ("y",c.parameter) and value = make_variable ("value",c.value_type) in
  let predicate = make_variable ("P",predicate_type c.parameter) in
  let fields (constructor : Datatype.constructor) = List.mapi (fun i -> function
    | Datatype.Field ty -> variant [y;value;predicate] (make_variable ("field_" ^ string_of_int i,ty))
    | Rec | Nested _ -> invalid_arg "container: a finite datatype layer has no recursive fields") constructor.arguments in
  let branch combine empty make (constructor : Datatype.constructor) =
    let arguments = fields constructor in
    let live = List.filter (fun argument -> type_equal (type_of argument) c.parameter) arguments in
    make_abstractions (arguments,match live with [] -> empty | _ -> combine (List.map make live)) in
  let branch_type (constructor : Datatype.constructor) = List.fold_right (fun argument range ->
    make_function_type ((match argument with Datatype.Field ty -> ty | Rec -> c.value_type | Nested _ -> assert false),range)) constructor.arguments prop_type in
  let expected = List.fold_right (fun constructor range -> make_function_type (branch_type constructor,range))
      datatype.constructors (make_function_type (c.value_type,prop_type)) in
  let substitution = type_match (type_of eliminator.combinator) expected [] in
  let combinator = instantiate substitution eliminator.combinator in
  let every_rules = List.map (instantiate_type_variables substitution) eliminator.equations in
  let case branches = make_applications (combinator,List.map branches datatype.constructors @ [value]) in
  let member = make_abstractions ([y;value],case (branch make_disjunctions falsity_term (fun argument -> make_equation (y,argument))))
  and every = make_abstractions ([predicate;value],case (branch make_conjunctions truth_term (fun argument -> make_application (predicate,argument)))) in
  let rules = every_rules @ layer.equations @ layer.position_rules in
  let reflexivity ty = let x = make_variable ("x",ty) in generalise x (reflexive x) in
  let a = make_variable ("a",c.parameter) and b = make_variable ("b",c.parameter) in
  let equal = make_equation (a,b) and at x = make_application (predicate,x) in
  let congruence = apply_to_term predicate (assumption equal) in
  let transport = [generalise_list [a;b] (discharge equal (discharge (at b) (equality_modus_ponens (sym congruence) (assumption (at b)))));
                   generalise_list [a;b] (discharge equal (discharge (at a) (equality_modus_ponens congruence (assumption (at a)))))] in
  let facts = reflexivity c.position_type :: reflexivity c.parameter :: transport in
  (* Split the value into its constructors and compute both sides. *)
  let by_cases goal = generalise_list (List.filter (fun variable -> List.exists (term_equal variable) (free_variables goal)) [predicate;y;value])
    (Tactics.prove ~bound:(List.fold_left (fun bound theorem -> World.join bound (grade theorem)) (term_support goal)
        (datatype.cases :: rules)) goal Tactics.(
      strip_assume_tac (specialise value datatype.cases) >>
      assum_list (fun assumptions -> conv_tac (Rewrite.rewrite_conversion assumptions) >>
        conv_tac beta_normalise_conversion >> conv_tac (Rewrite.rewrite_conversion rules) >>
        conv_tac beta_normalise_conversion >> Iprover.iprover ~depth:8 facts))) in
  let member_law = Conversion_proof.by_normal (member_statement c member)
      (by_cases (make_equation (make_applications (member,[y;value]),Container.member c y value)))
  and every_law = Conversion_proof.by_normal (every_statement c every)
      (by_cases (make_equation (make_applications (every,[predicate;value]),Container.every c predicate value))) in
  every,every_law,member,member_law,every_rules

let from_equivalence container equivalence =
  let c = container.Container.presentation in
  let relation = make_variable ("R",make_function_type (c.parameter,make_function_type (c.parameter,prop_type))) in
  let left = make_variable ("left",c.value_type) and right = make_variable ("right",c.value_type) in
  let equivalence = specialise_list [relation;left;right] equivalence in
  let public = right_side (conclusion equivalence) in
  let preserved = equality_modus_ponens (sym equivalence) (assumption public) in
  make_abstractions ([relation;left;right],public),generalise_list [relation;left;right] (discharge public preserved)

let from_interface ?public_membership ?exact signature ~(datatype : Datatype.t) ~container ~(mapping : Container_map.t) ~lifting ~preserves
    ~map_equations ~related_equations =
  let c = container.Container.presentation in
  if not (type_equal datatype.ty c.value_type) then
    invalid_arg "container: the public interface datatype must match the certified carrier";
  let constructors = List.map (fun (constructor : Datatype.constructor) -> constructor.constant) datatype.constructors in
  let mapping = Container_map.certify signature container ~target_parameter:mapping.target_parameter
      ~constant:mapping.constant ~computation:mapping.computation in
  let relation_type = make_function_type (c.parameter,make_function_type (c.parameter,prop_type)) in
  let expected_type = make_function_type (relation_type,make_function_type (c.value_type,make_function_type (c.value_type,prop_type))) in
  if not (Signature.admits_term signature lifting && free_variables lifting = [] && type_equal (type_of lifting) expected_type) then
    invalid_arg "container: a public relation lift must be a closed operation of the required type";
  let relation = make_variable ("R",relation_type) and left = make_variable ("left",c.value_type)
  and right = make_variable ("right",c.value_type) in
  let expected = make_iterated_forall ([relation;left;right],make_implication (
    make_applications (lifting,[relation;left;right]),Container.related c relation left right)) in
  let normalize = Conversion_proof.beta_eta in
  let normal = normalize expected and supplied = conversion_rule normalize preserves in
  if not (alpha_equal (snd (destruct_equation (conclusion normal))) (conclusion supplied)) then
    Refusal.refuse ("container: the preservation law supplied for the relation lift"
              ^ (if is_constant lifting then " " ^ fst (destruct_constant lifting) else "")
              ^ " does not state that the lift implies the container's relation");
  let preserves = equality_modus_ponens (sym normal) supplied in
  let check operation theorem =
    if context theorem <> [] || hypotheses theorem <> [] then invalid_arg "container: interface equations must be closed";
    Proof_state.certify signature (Tactics.mk_goal ~bound:(grade theorem) (conclusion theorem)) ~operation theorem in
  ignore (check "observation container admissibility" container.admissibility);
  ignore (check "observation container representation" container.representation);
  let preserves = check "public observation relation lift" preserves in
  let map_equations = List.map (check "public observation map equation") map_equations in
  let related_equations = List.map (check "public observation relation equation") related_equations in
  List.iter (fun constructor ->
    if not (Signature.admits_term signature constructor) then
      invalid_arg "container: the public interface datatype belongs to another signature") constructors;
  List.iter (fun theorem -> ignore (check "public observation datatype" theorem))
    (datatype.cases :: datatype.induct :: datatype.recursion :: Datatype.distinct datatype @ datatype.injective);
  let every,every_law,member,member_law,every_rules = match public_membership with
    | None -> semantic container
    | Some (member,member_law,every,every_member) ->
        let member_law = check "public observation membership" member_law
        and every_member = check "public observation universal predicate" every_member in
        if not (Signature.admits_term signature member && Signature.admits_term signature every) then
          invalid_arg "container: public membership operations belong to another signature";
        let member_law = Conversion_proof.by_normal (member_statement c member) member_law
        and every_member = Conversion_proof.by_normal (every_member_statement every member) every_member in
        membership container ~member ~member_law ~every ~every_member ~every_rules:[] in
  {container;mapping;map_equations;unfold_rules=map_equations;
   rules=map_equations @ List.filter (fun fact ->
       not (List.exists (fun known -> alpha_equal (conclusion known) (conclusion fact)) map_equations)) related_equations;
   observation_rules=[];lifting;preserves;components=[];constructors;every;every_law;member;member_law;every_rules;
   relation=Deferred.defer (fun () -> Result.map (fun (relation,law) ->
     if not (Signature.admits_term signature relation && free_variables relation = []) then
       invalid_arg "container: an exact relation lift must be a closed operation of the signature";
     relation,check "exact public relation lift" law)
     (match exact with
      | Some exact -> Deferred.force exact
      | None -> Error "the relation lift of a datatype without a registered interface is not proved exact"))}

(* [⊢ ∀P Q value. (∀x. P x ⇒ Q x) ⇒ every P value ⇒ every Q value], from
   [⊢ ∀P value. every P value = (∀y. member y value ⇒ P y)]. *)
let every_monotone ~every every_member =
  let predicate_variable,_ = destruct_forall (conclusion every_member) in
  let element,_ = destruct_function_type (type_of predicate_variable) in
  let value_type,_ = destruct_function_type (snd (destruct_function_type (type_of every))) in
  let p = make_variable ("P",predicate_type element) and q = make_variable ("Q",predicate_type element) in
  let value = make_variable ("value",value_type) and x = make_variable ("x",element) in
  let stronger = make_forall (x,make_implication (make_application (p,x),make_application (q,x))) in
  let at predicate = specialise_list [predicate;value] every_member in
  let source = make_applications (every,[p;value]) in
  let members = equality_modus_ponens (at p) (assumption source) in
  let y,body = destruct_forall (conclusion members) in
  let present,_ = destruct_implication body in
  let held = modus_ponens (specialise y (assumption stronger)) (modus_ponens (specialise y members) (assumption present)) in
  let target = equality_modus_ponens (sym (at q)) (generalise y (discharge present held)) in
  generalise_list [p;q;value] (discharge stronger (discharge source target))

let register_interface ?equal_by ?compare_by ?total environment ~datatype ~parameter (layer : t) ~related_equations
    ~member_equations ~every_equations ~related_monotone =
  let signature = Environment.signature environment in
  let every_member = every_member layer in
  let layer = from_interface signature ~datatype ~container:layer.container ~mapping:layer.mapping
      ~lifting:layer.lifting ~preserves:layer.preserves ~map_equations:layer.map_equations ~related_equations
      ~public_membership:(layer.member,layer.member_law,layer.every,every_member) ~exact:layer.relation in
  let entry = Container_interface_registry.make ?equal_by ?compare_by ?total signature ~value_type:datatype.ty ~parameter
      ~target_parameter:layer.mapping.target_parameter ~mapping:layer.mapping.constant
      ~map_equations:layer.map_equations ~lifting:layer.lifting ~related_equations
      ~member:layer.member ~member_equations ~every:layer.every ~every_equations
      ~monotone:[every_monotone ~every:layer.every every_member;related_monotone] in
  Environment.register_container_interface environment entry

(* {1 Public forms} *)

(* The canonical names of the constants a term mentions. *)
let rec constants term acc =
  if is_constant term then fst (destruct_constant term) :: acc
  else if is_application term then
    let operator,operand = destruct_application term in
    constants operator (constants operand acc)
  else if is_abstraction term then constants (snd (destruct_abstraction term)) acc
  else acc

let internal_constant term = List.find_opt Generated_name.is_internal (constants term [])

let rec eta_reduce term =
  match Matching.eta_conversion term with
  | exception Refusal.Refused _ -> term
  | th ->
      let reduced = right_side (conclusion th) in
      if alpha_equal reduced term then term else eta_reduce reduced

(* [⊢ ∀x̄. m x̄ = λvalue. rhs] from a map equation [⊢ ∀x̄ value. m x̄ value =
   rhs] whose last argument is a variable of its own, so that the map
   unfolds where it is passed to another map unapplied; none for an
   equation on a constructor. *)
let unapplied equation =
  let variables,body = strip_forall (conclusion equation) in
  match List.rev variables with
  | [] -> None
  | value :: others ->
      let left,_ = destruct_equation body in
      if is_application left && term_equal (operand left) value
         && not (List.exists (term_equal value) (free_variables (operator left))) then
        let abstracted = abstraction_congruence value (specialise_list variables equation) in
        let short = Matching.eta_conversion (left_side (conclusion abstracted)) in
        Some (generalise_list (List.rev others) (transitivity (sym short) abstracted))
      else None

let tidy operation law =
  match Rewrite.rewrite_conversion [] operation with
  | exception Refusal.Refused _ -> operation,law
  | simplified ->
      let tidied = right_side (conclusion simplified) in
      if alpha_equal tidied operation then operation,law
      else
        let variables,_ = strip_forall (conclusion law) in
        let restated = List.fold_left apply_to_theorem (sym simplified) variables in
        tidied,generalise_list variables (transitivity restated (specialise_list variables law))

let public_map (layer : t) =
  let container = layer.container and mapping = layer.mapping in
  let f = make_variable ("f",make_function_type (container.presentation.parameter,mapping.target_parameter)) in
  let value = make_variable ("value",container.presentation.value_type) in
  let applied = make_applications (mapping.constant,[f;value]) in
  let equations = layer.unfold_rules @ layer.map_equations in
  let unfold = then_conversion (Rewrite.rewrite_conversion (equations @ List.filter_map unapplied equations))
      (then_conversion beta_normalise_conversion Matching.binder_eta_conversion) in
  let unfolded = try unfold applied with Refusal.Refused {origin = Not_applicable; _} -> reflexive applied in
  let map = eta_reduce (make_abstractions ([f;value],right_side (conclusion unfolded))) in
  let left = make_applications (map,[f;value]) in
  map,generalise_list [f;value] (transitivity (beta_normalise_conversion left) (sym unfolded))

module Make (D : Datatype.Package) (Unit : Unit_representation.S) (Tuple : Tuple.S) = struct
  module Layers = Container_datatype.Make (D) (Unit)
  module Recursive_layers = Container_recursive_datatype.Make (D) (Unit)
  module Products = Container_product.Make (D) (Tuple)
  module Polynomials = Container_polynomial.Make (D)
  module Recursive_polynomials = Container_recursive_polynomial.Make (D)

  (* The certified container, derived map and public relation lift of a
     datatype whose fields have certified layers of their own, recursive
     children, marked [None], being the container's holes. *)
  type composite = {
    certified : Container.t;
    derived : Container_map.t;
    derived_equations : thm list;
    relator : term;
    relator_equations : thm list;
    preserved : thm;
    contents_equations : thm list;
    relation_equations : simple_type -> thm list * thm list;
        (* The container's relation on constructors at a target, as
           {!Container_constructor.relation_equations} states it. *)
  }

  let composite environment ~name ~related_name ~parameter datatype ~(fields : t option list list) =
    let generated role = Generated_name.internal role name in
    let signature () = Environment.signature environment in
    let field select = List.map (List.map (Option.map select)) fields in
    if List.exists (List.exists Option.is_none) fields then
      let shape = Recursive_polynomials.shape environment ~name:(generated "shape") ~parameter datatype
          ~fields:(field (fun (field : t) -> field.container)) in
      let positions = Recursive_polynomials.positions environment ~name:(generated "positions") shape in
      let prepared = Recursive_polynomials.prepare environment ~name:(generated "graphs") positions in
      let certified = Container_recursive_polynomial.certify (signature ()) prepared in
      let derived = Container_map.define environment ~name:(generated "map") certified in
      let derived_equations = Container_recursive_polynomial.mapping_equations (signature ()) prepared
          ~container:certified ~mapping:derived ~fields:(field (fun (field : t) -> field.mapping)) in
      let relator = Recursive_polynomials.relator environment ~name:related_name prepared
          ~fields:(field (fun (field : t) -> field.lifting)) in
      let preserved = Container_recursive_polynomial.relation_preserves (signature ()) prepared relator
          ~fields:(field (fun (field : t) -> field.preserves)) in
      {certified;derived;derived_equations;relator=relator.constant;relator_equations=relator.equations;preserved;
       contents_equations=prepared.equations;
       relation_equations=(fun target -> Container_recursive_polynomial.constructor_relation_equations ~target prepared)}
    else
      let field select = List.map (List.map (fun field -> select (Internal_error.expected "the field" field))) fields in
      let shape = Polynomials.shape environment ~name:(generated "shape") ~parameter datatype
          ~fields:(field (fun (field : t) -> field.container)) in
      let positions = Polynomials.positions environment ~name:(generated "positions") shape in
      let prepared = Polynomials.prepare environment ~name:(generated "graphs") positions in
      let certified = Container_polynomial.certify (signature ()) prepared in
      let derived = Container_map.define environment ~name:(generated "map") certified in
      let derived_equations = Container_polynomial.mapping_equations (signature ()) prepared ~container:certified
          ~mapping:derived ~fields:(field (fun (field : t) -> field.mapping)) in
      let relator = Polynomials.relator environment ~name:related_name prepared
          ~fields:(field (fun (field : t) -> field.lifting)) in
      let preserved = Container_polynomial.relation_preserves (signature ()) prepared relator
          ~fields:(field (fun (field : t) -> field.preserves)) in
      {certified;derived;derived_equations;relator=relator.constant;relator_equations=relator.equations;preserved;
       contents_equations=prepared.equations;
       relation_equations=(fun target -> Container_polynomial.constructor_relation_equations ~target prepared)}

  let from_composite environment ~datatype ~(fields : t option list list) parts =
    let layer = from_interface (Environment.signature environment) ~datatype ~container:parts.certified
        ~mapping:parts.derived ~lifting:parts.relator ~preserves:parts.preserved ~map_equations:parts.derived_equations
        ~related_equations:parts.relator_equations in
    let components = List.concat_map (List.filter_map Fun.id) fields in
    {layer with components;rules=layer.rules @ List.concat_map (fun (field : t) -> field.rules) components;
     observation_rules=layer.map_equations @ parts.relator_equations
                       @ List.concat_map (fun (field : t) -> field.observation_rules) components}

  let polynomial environment ~name ~related_name ~parameter datatype ~(fields : t list list) = Environment.transaction environment (fun () ->
    let fields = List.map (List.map Option.some) fields in
    from_composite environment ~datatype ~fields (composite environment ~name ~related_name ~parameter datatype ~fields))

  let recursive_polynomial environment ~name ~related_name ~parameter datatype ~(fields : t option list list) =
    Environment.transaction environment (fun () ->
      from_composite environment ~datatype ~fields (composite environment ~name ~related_name ~parameter datatype ~fields))

  (* Whether a field holds the live parameter under a function, a product
     or another datatype. *)
  let held_inside ~parameter ty = type_member parameter (type_variables ty) && not (type_equal ty parameter)

  (* A field layer as the structural container of a datatype nesting
     itself in containers reads it. *)
  let field_of (layer : t) =
    {Container_recursive_datatype.container=layer.container;mapping=layer.mapping;lifting=layer.lifting;
     preserves=layer.preserves;relation=(fun ~target -> relation_at layer ~target)}

  (* The layers of the fields of [datatype] holding the live parameter
     inside other types, for each constructor and argument. *)
  let field_layers ~create environment ~name ~parameter (datatype : Datatype.t) =
    List.mapi (fun i (constructor : Datatype.constructor) -> List.mapi (fun j -> function
      | Datatype.Field ty when held_inside ~parameter ty ->
          Some (create environment ~name:(Generated_name.internal ("field_" ^ string_of_int i ^ "_" ^ string_of_int j) name)
                  ~parameter ty)
      | Field _ | Rec | Nested _ -> None) constructor.arguments) datatype.constructors

  (* The structural container of a recursive datatype, nested in
     containers or not, whose [fields] hold the live parameter inside other
     types with layers of their own. *)
  let recursive environment ~name ~related_name ~parameter ?(fields=[]) datatype = Environment.transaction environment (fun () ->
    let generated role = Generated_name.internal role name in
    let prepared = Recursive_layers.prepare environment ~name:(generated "container") ~parameter
        ~fields:(List.map (List.map (Option.map field_of)) fields) datatype in
    let container = Recursive_layers.certify (Environment.signature environment) prepared in
    let mapping = Container_map.define environment ~name:(generated "map") container in
    let map_equations = Container_recursive_datatype.mapping_equations prepared ~container ~mapping in
    let relator = Recursive_layers.relator environment ~name:related_name prepared in
    let preserves = Container_recursive_datatype.relation_preserves prepared relator in
    let layer = from_interface (Environment.signature environment) ~datatype ~container ~mapping
        ~lifting:relator.constant ~preserves ~map_equations ~related_equations:relator.equations in
    let components = List.concat_map (List.filter_map Fun.id) fields in
    {layer with components;rules=layer.rules @ List.concat_map (fun (field : t) -> field.rules) components;
     observation_rules=layer.map_equations @ relator.equations
                       @ List.concat_map (fun (field : t) -> field.observation_rules) components})

  (* Whether a field of the datatype holds the live parameter under a
     function, a product or another datatype. *)
  let composite_fields ~parameter (datatype : Datatype.t) =
    List.exists (fun (constructor : Datatype.constructor) -> List.exists (function
      | Datatype.Field ty -> held_inside ~parameter ty
      | Rec | Nested _ -> false) constructor.arguments) datatype.constructors

  let nested (datatype : Datatype.t) = List.exists (fun (constructor : Datatype.constructor) ->
    List.exists (function Datatype.Nested _ -> true | Field _ | Rec -> false) constructor.arguments) datatype.constructors

  (* The derivations the public operations of a registered datatype are
     checked against: those of its structural container where it is nested
     in containers or each field holds the parameter itself, holds none of
     it or recurses directly, with the layers of the fields holding it
     inside other types, and otherwise those assembled from the layers of
     its fields. *)
  type derivation =
    | Structural of Container_recursive_datatype.prepared * t list
    | Composite of composite * t list

  let reconstruct ~create environment ~name ~parameter value_type (entry : Container_interface_registry.entry) =
    Environment.transaction environment (fun () ->
        let generated role = Generated_name.internal role name in
        let source_name,_ = destruct_type value_type in
        let datatype = Datatype.datatype environment (Ident.of_string source_name) in
        let datatype = Datatype.instantiate (type_match datatype.ty value_type []) datatype in
        let signature () = Environment.signature environment in
        let derivation,container,derived =
          if composite_fields ~parameter datatype && not (nested datatype) then
            let fields = List.mapi (fun i (constructor : Datatype.constructor) -> List.mapi (fun j -> function
              | Datatype.Field ty -> Some (create environment ~name:(generated ("field_" ^ string_of_int i ^ "_" ^ string_of_int j))
                  ~parameter ty)
              | Rec -> None
              | Nested _ -> assert false) constructor.arguments)
                datatype.constructors in
            let parts = composite environment ~name ~related_name:(generated "related") ~parameter datatype ~fields in
            Composite (parts,List.concat_map (List.filter_map Fun.id) fields),parts.certified,parts.derived
          else
            let fields = field_layers ~create environment ~name ~parameter datatype in
            let prepared = Recursive_layers.prepare environment ~name:(generated "container") ~parameter
                ~fields:(List.map (List.map (Option.map field_of)) fields) datatype in
            let container = Recursive_layers.certify (signature ()) prepared in
            Structural (prepared,List.concat_map (List.filter_map Fun.id) fields),container,
            Container_map.define environment ~name:(generated "map") container in
        let source_variables = type_variables entry.value_type in
        let auxiliaries = List.sort_uniq type_compare (List.concat_map term_type_variables
            (entry.mapping :: entry.lifting :: entry.member :: entry.every
             :: List.map conclusion (entry.map_equations @ entry.related_equations @ entry.member_equations @ entry.every_equations)))
          |> List.filter (fun variable -> not (type_member variable source_variables)) in
        let avoid = ref (type_variables value_type @ source_variables @ auxiliaries @ [derived.target_parameter]) in
        let fresh i =
          let rec choose name =
            let variable = make_type_variable name in
            if type_member variable !avoid then choose (name ^ "'") else (avoid := variable :: !avoid; variable) in
          choose ("interface_" ^ string_of_int i) in
        let renamings = List.mapi (fun i variable -> fresh i,to_type_variable variable) auxiliaries in
        let source_substitution = type_match entry.value_type value_type [] in
        let renamed_target = substitute_types renamings entry.target_parameter in
        let target_substitution = [derived.target_parameter,to_type_variable renamed_target] in
        let instance term = instantiate target_substitution (instantiate source_substitution (instantiate renamings term)) in
        let equation theorem = instantiate_type_variables target_substitution (instantiate_type_variables source_substitution (instantiate_type_variables renamings theorem)) in
        let constant = instance entry.mapping in
        let map_equations = List.map equation entry.map_equations in
        (* Fields' layers compute their own operations, and an equation
           of the public operations whose last argument is a variable of its
           own also unfolds where the operation is passed unapplied. *)
        let components = match derivation with Structural (_,components) | Composite (_,components) -> components in
        let field_rules = let rules = List.concat_map (fun (component : t) -> component.unfold_rules @ component.rules) components in
          rules @ List.filter_map unapplied rules in
        let public_equations = if components = [] then map_equations
          else map_equations @ List.filter_map unapplied map_equations in
        let derived_equations = match derivation with
          | Structural (prepared,_) -> Container_recursive_datatype.mapping_equations prepared ~container ~mapping:derived
          | Composite (parts,_) -> parts.derived_equations in
        let compatible = Container_compatibility.mapping datatype ~derived ~rules:(derived_equations @ field_rules)
            ~constant ~equations:public_equations in
        let computation = Rewrite.pure_rewrite_rule [compatible] derived.computation in
        let mapping = Container_map.certify (signature ()) container ~target_parameter:derived.target_parameter
            ~constant ~computation in
        let relator,relator_equations,preserves = match derivation with
          | Structural (prepared,_) ->
              let derived = Recursive_layers.relator environment ~name:(generated "related") prepared in
              derived.constant,derived.equations,Container_recursive_datatype.relation_preserves prepared derived
          | Composite (parts,_) -> parts.relator,parts.relator_equations,parts.preserved in
        let lifting = instance entry.lifting in
        let related_equations = List.map equation entry.related_equations in
        let compatible = Container_compatibility.relator datatype ~derived:relator ~rules:(relator_equations @ field_rules)
            ~constant:lifting ~equations:related_equations in
        let preserves = Rewrite.pure_rewrite_rule [compatible] preserves in
        (* The public membership and universal predicate are checked against
           the container's stored values by structural induction. *)
        let member = instance entry.member and every = instance entry.every in
        let member_equations = List.map equation entry.member_equations
        and every_equations = List.map equation entry.every_equations in
        let c = container.presentation in
        let rules = match derivation with
          | Structural (prepared,_) -> prepared.equations @ Container_recursive_datatype.nested_readings prepared
          | Composite (parts,_) -> parts.contents_equations in
        let member_law = Container_compatibility.member datatype c ~rules
            ~fields:(List.map (fun (component : t) -> component.member_law) components)
            ~constant:member ~equations:member_equations in
        let every_member = Container_compatibility.every ~fields:(List.map every_member components) datatype c ~every ~member
            ~every_equations ~member_equations in
        (* Monotonicity, which only registration records, is proved on demand. *)
        let related_monotone = lazy (
          let fields = List.filter_map lifting_monotone components in
          Container_compatibility.relator_monotone ~fields datatype ~derived:relator
            ~rules:(relator_equations @ field_rules) ~constant:lifting ~compatible) in
        (* A lift polymorphic in its target relates values at the map's
           target exactly. *)
        (* Exactness is proved on first use, as only a datatype stored in
           this one relates through it. *)
        let exact = Deferred.defer @@ fun () ->
          let target = mapping.target_parameter in
          let relation_type = make_function_type (make_function_type (parameter,make_function_type (target,prop_type)),
              make_function_type (value_type,make_function_type (substitute_types [target,to_type_variable parameter] value_type,
                prop_type))) in
          let ( let* ) = Result.bind in
          match as_constant lifting with
          | None -> Error "its relation lift is not a constant"
          | Some (name,_) ->
              match make_constant_at_type (signature ()) (name,relation_type) with
              | exception Refusal.Refused {reason = message; _} ->
                  Error ("its relation lift " ^ name ^ " does not relate values at two element types: " ^ message)
              | relation ->
                  (* A lift whose equations do not settle the equivalence
                     is still an interface, but not an exact one. *)
                  match derivation with
                  | Composite (parts,components) ->
                      (* Each field's layer must have an exact lift of its
                         own, which the datatype's lift relates it by. *)
                      let* fields = List.fold_right (fun component fields ->
                          let* field = relation_at component ~target in
                          let* fields = fields in
                          Ok (snd field :: fields)) components (Ok []) in
                      let same,different = parts.relation_equations target in
                      (match Container_compatibility.relation datatype container.presentation ~constant:relation
                               ~equations:related_equations ~same ~different ~fields with
                       | law -> Ok (relation,law)
                       | exception Refusal.Refused {reason = message; _} -> Error ("its relation lift " ^ name ^ " is not proved exact: " ^ message))
                  | Structural (prepared,_) ->
                      match Container_recursive_datatype.relation_equivalence prepared ~constant:relation
                              ~equations:related_equations with
                      | law -> Ok (relation,law)
                      | exception Refusal.Refused {reason = message; _} -> Error ("its relation lift " ^ name ^ " is not proved exact: " ^ message) in
        from_interface (signature ()) ~datatype ~container ~mapping ~lifting ~preserves ~exact
          ~map_equations ~related_equations ~public_membership:(member,member_law,every,every_member),
        (related_equations,member_equations,every_equations,related_monotone))

  (* {2 Comprehensions of certified types} *)

  (* The comprehension a type names, when it is not a datatype. *)
  let comprehension environment value_type =
    match as_type value_type with
    | None -> None
    | Some (name,_) ->
        match Datatype.datatype_opt environment (Ident.of_string name) with
        | Some _ -> None
        | None ->
            Option.map (fun (subtype : Subtype.t) -> Subtype.instantiate (type_match subtype.ty value_type []) subtype)
              (Subtype.of_type (Environment.signature environment) value_type)

  (* The four statements a comprehension's operations are registered with,
     each stating the operation at [rep value] through the host's public
     operation, and the invariance of its predicate. *)
  type 'a operations = { map : 'a; related : 'a; member : 'a; every : 'a; invariance : 'a }

  (* The comprehension's layer, its operations [mapping] (with [target], the
     type variable its target type replaces the parameter by), [lifting],
     [member] and [every] given at [value_type]; [laws] proves or checks the
     statements. The host's layer is declared under [name]. Returns the
     layer, the laws and the agreement of [every] with [member]. *)
  let comprehension_layer ~create environment ~name ~parameter ~target value_type subtype ~mapping ~lifting ~member ~every ~laws =
    let generated role = Generated_name.internal role name in
    let signature () = Environment.signature environment in
    let host_type = snd (destruct_function_type (type_of subtype.Subtype.rep)) in
    let shown ty = Printer.string_of_type (Printer.options (Environment.syntax environment)) ty in
    let host = try create environment ~name:(generated "host") ~parameter host_type with Refusal.Refused {origin; reason = message} ->
      Refusal.refuse_as origin ("container: the comprehension " ^ shown value_type ^ " is of " ^ shown host_type
                ^ ", which has no certified container: " ^ message) in
    let map,map_law = public_map host in
    let retarget = [target,to_type_variable host.mapping.target_parameter] in
    let map = instantiate retarget map and map_law = instantiate_type_variables retarget map_law in
    let host_mapping = if type_equal target host.mapping.target_parameter then host.mapping
      else Container_map.certify (signature ()) host.container ~target_parameter:target
          ~constant:(instantiate retarget host.mapping.constant)
          ~computation:(instantiate_type_variables retarget host.mapping.computation) in
    let host_member,host_member_law = tidy host.member host.member_law
    and host_every,host_every_law = tidy host.every host.every_law in
    let host_every_member = every_member_at host.container ~every:host_every ~member:host_member
        ~member_law:host_member_law ~every_law:host_every_law in
    List.iter (fun (role,term) -> match internal_constant term with
      | Some internal ->
          Refusal.refuse ("container: the " ^ role ^ " of " ^ shown host_type ^ ", of which " ^ shown value_type
                    ^ " is a comprehension, is not public: it mentions " ^ internal)
      | None -> ()) ["map",map;"relation lift",host.lifting;"membership",host_member;"universal predicate",host_every];
    let rep = subtype.rep in
    let represent value = make_application (rep,value) in
    let v = make_variable ("value",value_type) and w = make_variable ("other",value_type) in
    let f = make_variable ("f",make_function_type (parameter,target)) in
    let r = make_variable ("R",make_function_type (parameter,make_function_type (parameter,prop_type))) in
    let y = make_variable ("y",parameter) and p = make_variable ("P",predicate_type parameter) in
    let statement variables left right = make_iterated_forall (variables,make_equation (left,normal right)) in
    let laws = laws {
        map = statement [f;v] (make_application (instantiate [target,to_type_variable parameter] rep,
                                                     make_applications (mapping,[f;v])))
            (make_applications (map,[f;represent v]));
        related = statement [r;v;w] (make_applications (lifting,[r;v;w]))
            (make_applications (host.lifting,[r;represent v;represent w]));
        member = statement [y;v] (make_applications (member,[y;v])) (make_applications (host_member,[y;represent v]));
        every = statement [p;v] (make_applications (every,[p;v])) (make_applications (host_every,[p;represent v]));
        invariance = Container_comprehension.invariance subtype ~map } in
    (* The host's map in place of its public form. *)
    let internal theorem = Rewrite.pure_rewrite_rule [conversion_rule beta_normalise_conversion map_law] theorem in
    let comprehension = Container_comprehension.make environment ~name:(generated "shape") ~unit:Unit.unit_tm
        ~unit_unique:Unit.unit_unique ~host:host.container ~host_map:host_mapping subtype
        ~invariance:(internal laws.invariance) in
    let computation = Container_comprehension.map_computation comprehension ~mapping ~law:(internal laws.map) in
    let certified = Container_map.certify (signature ()) comprehension.container ~target_parameter:target ~constant:mapping
        ~computation in
    let premise = make_applications (lifting,[r;v;w]) in
    let public = equality_modus_ponens (specialise_list [r;v;w] laws.related) (assumption premise) in
    let semantic = Container_proof.discharge_premise (specialise_list [r;represent v;represent w] host.preserves) public in
    let lifted = Container_proof.discharge_premise
        (specialise_list [r;v;w] (Container_comprehension.related_preserves comprehension)) semantic in
    let preserves = generalise_list [r;v;w] (discharge premise lifted) in
    let c = comprehension.container in
    let member_law = Conversion_proof.by_normal (member_statement c.presentation member)
        (generalise_list [y;v] (chain (specialise_list [y;v] laws.member) (specialise_list [y;represent v] host_member_law))) in
    let members = generalise y (sym (specialise_list [y;v] laws.member)) in
    let every_member = chain (specialise_list [p;v] laws.every) (specialise_list [p;represent v] host_every_member) in
    let every_member = Rewrite.pure_rewrite_rule [members] (conversion_rule beta_normalise_conversion every_member) in
    let every_member = Conversion_proof.by_normal (every_member_statement every member) (generalise_list [p;v] every_member) in
    let every,every_law,member,member_law,every_rules = membership c ~member ~member_law ~every ~every_member ~every_rules:[] in
    {container=c;mapping=certified;map_equations=[];unfold_rules=[];rules=[];observation_rules=[];lifting;preserves;components=[host];
     constructors=[];every;every_law;member;member_law;every_rules;
     relation=Deferred.settled (Error "the relation lift of a comprehension is not proved exact")},laws,every_member

  (* Reuse a comprehension's registered interface at [value_type], its
     stored laws checked against the host's public operations there. *)
  let reconstruct_comprehension ~create environment ~name ~parameter value_type subtype (entry : Container_interface_registry.entry) =
    Environment.transaction environment (fun () ->
      let avoid = type_variables value_type in
      let rec fresh name =
        let variable = make_type_variable name in
        if type_member variable avoid then fresh (name ^ "'") else variable in
      let target = fresh "comprehension_target" in
      let substitution = (target,to_type_variable entry.target_parameter) :: type_match entry.value_type value_type [] in
      let instance = instantiate substitution and law = instantiate_type_variables substitution in
      let single = function
        | [equation] -> law equation
        | _ -> invalid_arg "container: a comprehension's interface records one equation for each operation" in
      let stored statement theorem =
        try Conversion_proof.by_normal statement theorem with Refusal.Refused {origin = Not_applicable; _} ->
          Refusal.refuse "container: the comprehension's registered operations no longer agree with its host type's" in
      let laws (statements : term operations) =
        {map=stored statements.map (single entry.map_equations);
         related=stored statements.related (single entry.related_equations);
         member=stored statements.member (single entry.member_equations);
         every=stored statements.every (single entry.every_equations);
         invariance=stored statements.invariance (law (Internal_error.expected "the invariance fact" entry.invariance))} in
      comprehension_layer ~create environment ~name ~parameter ~target value_type subtype ~mapping:(instance entry.mapping)
        ~lifting:(instance entry.lifting) ~member:(instance entry.member) ~every:(instance entry.every) ~laws)

  (* A registered interface rebuilt at a value type and live parameter is
     the same layer wherever this theory asks for it again. *)
  let registered_with ~create environment ~name ~parameter value_type =
    match Container_interface_registry.find (Environment.container_interfaces environment) ~value_type ~parameter with
    | None -> None
    | Some entry ->
        match Environment.reconstructed environment (function
            | Registered_layer {value_type = known; parameter = live; layer}
              when type_equal known value_type && type_equal live parameter -> Some layer
            | _ -> None) with
        | Some _ as layer -> layer
        | None ->
        (* A layer already rebuilt under other names of the type variables
           is the same layer at these. *)
        match Environment.reconstructed environment (function
            | Registered_layer {value_type = known; parameter = live; layer} ->
                Option.map (fun substitution -> rename substitution layer) (renaming ~known ~live ~value_type ~parameter layer)
            | _ -> None) with
        | Some layer ->
            Environment.record_reconstruction environment (Registered_layer {value_type; parameter; layer});
            Some layer
        | None ->
            (* The interface is reconstructed with those of its fields'
               types that its own theory saw, whether or not they are
               visible here. *)
            Environment.with_supporting_interfaces environment @@ fun () ->
            let layer = match entry.invariance,comprehension environment value_type with
              | Some _,Some subtype ->
                  let layer,_,_ = reconstruct_comprehension ~create environment ~name ~parameter value_type subtype entry in layer
              | _ -> fst (reconstruct ~create environment ~name ~parameter value_type entry) in
            Environment.record_reconstruction environment (Registered_layer {value_type; parameter; layer});
            Some layer

  (* The optional operations a specification adopts, each with the facts
     that mention it, and the remaining facts, the equations of the four
     operations. *)
  let optional_operations (spec : Container_interface_spec.t) ~value_type ~parameter ~target_parameter ~facts =
    let adopt kind = Option.map (Container_interface_registry.operation kind ~value_type ~parameter ~target_parameter ~facts) in
    let equal_by = adopt Container_interface_registry.Equal_by spec.equal_by
    and compare_by = adopt Container_interface_registry.Compare_by spec.compare_by
    and total = adopt Container_interface_registry.Total spec.total in
    let laws = List.concat_map (fun (operation : Container_interface_registry.operation) -> operation.laws)
        (List.filter_map Fun.id [equal_by;compare_by;total]) in
    (equal_by,compare_by,total),List.filter (fun fact -> not (List.memq fact laws)) facts

  (* A comprehension's operations are checked through its representation:
     each is proved, from the facts cited, to be the host's public operation
     at [rep value], and the invariance proof given is checked against the
     host's public map. *)
  let register_comprehension ~create environment ~name (spec : Container_interface_spec.t) ~facts invariance =
    Environment.transaction environment (fun () ->
      let show term = Printer.string_of_term (Printer.options (Environment.syntax environment)) term in
      let parameter,target_parameter,value_type = try
        let function_type,remaining = destruct_function_type (type_of spec.mapping) in
        let parameter,target_parameter = destruct_function_type function_type in
        parameter,target_parameter,fst (destruct_function_type remaining)
        with Refusal.Refused _ -> Refusal.refuse "container: map must take one element function and one value of the comprehension" in
      if not (is_type_variable parameter && is_type_variable target_parameter)
          || type_member target_parameter (type_variables value_type) then
        Refusal.refuse "container: map needs one independent source and target element type variable";
      let subtype = match comprehension environment value_type with
        | Some subtype -> subtype
        | None -> Refusal.refuse ("container: " ^ Ident.to_string spec.datatype ^ " is not a comprehension") in
      (match Container_interface_registry.find (Environment.container_interfaces environment) ~value_type ~parameter with
       | Some _ -> Refusal.refuse "container: a public interface is already registered for this type and live parameter"
       | None -> ());
      let at_type role operation expected = try instantiate (type_match (type_of operation) expected []) operation
        with Refusal.Refused _ -> Refusal.refuse ("container: " ^ role ^ " does not have the type of the comprehension's " ^ role) in
      let lifting = at_type "related" spec.lifting (make_function_type (make_function_type (parameter,make_function_type (parameter,prop_type)),
          make_function_type (value_type,make_function_type (value_type,prop_type))))
      and member = at_type "member" spec.member (make_function_type (parameter,make_function_type (value_type,prop_type)))
      and every = at_type "every" spec.every (make_function_type (predicate_type parameter,make_function_type (value_type,prop_type))) in
      let (equal_by,compare_by,total),facts = optional_operations spec ~value_type ~parameter ~target_parameter ~facts in
      let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem)) World.intuitionistic facts in
      let ss = Simp.addsimps Simp.basic_ss (facts @ Tuple.rewrites @ [Tuple.Product.pair_eta]) in
      let prove role statement =
        try Tactics.prove ~bound statement Tactics.(repeat gen_tac >> Reasoner.auto ~ss [] >> Reasoner.force ~ss [])
        with Refusal.Refused {origin = Not_applicable | Grade_exceeded as origin; _} ->
          Refusal.refuse_as origin ("container: the facts given do not show that the " ^ role ^ " satisfies " ^ show statement) in
      (* The invariance proved, at the type variables of this statement. *)
      let given statement =
        let quantified theorem = match strip_forall theorem with
          | f :: value :: _,_ -> type_of f,type_of value
          | _ -> Refusal.refuse "container: the invariance proof must quantify a function and a value" in
        let source_function,source_value = quantified (conclusion invariance)
        and expected_function,expected_value = quantified statement in
        let matching = match type_match_opt source_value expected_value (type_match source_function expected_function []) with
          Some matched -> matched
          | None -> Refusal.refuse ("container: the proof given does not state " ^ show statement) in
        try Conversion_proof.by_normal statement (instantiate_type_variables matching invariance)
        with Refusal.Refused _ -> Refusal.refuse ("container: the proof given does not state " ^ show statement) in
      let laws (statements : term operations) =
        {map=prove "map" statements.map;related=prove "relation lift" statements.related;
         member=prove "membership" statements.member;every=prove "universal predicate" statements.every;
         invariance=given statements.invariance} in
      let _,laws,every_member = comprehension_layer ~create environment ~name ~parameter ~target:target_parameter value_type subtype
          ~mapping:spec.mapping ~lifting ~member ~every ~laws in
      let entry = Container_interface_registry.make ~invariance:laws.invariance ?equal_by ?compare_by ?total
          (Environment.signature environment)
          ~value_type ~parameter ~target_parameter ~mapping:spec.mapping ~map_equations:[laws.map] ~lifting
          ~related_equations:[laws.related] ~member ~member_equations:[laws.member] ~every ~every_equations:[laws.every]
          ~monotone:[every_monotone ~every every_member] in
      Environment.register_container_interface environment entry)

  (* The constants a fact defines: the heads of the left sides of its
     equations, under their quantifiers. *)
  let defined fact =
    List.filter_map (fun conjunct ->
        let _,body = strip_forall (conclusion conjunct) in
        if is_equation body then
          let head,_ = strip_applications (left_side body) in
          if is_constant head then Some head else None
        else None) (Logic.conjuncts fact)

  (* The facts that state one of a datatype's interface operations: those
     that mention it, with those that mention none of the operations but
     define a constant the chosen facts are stated through, such as the
     datatype's eliminator or a vocabulary's composition, in the order
     given. *)
  let equations_of ~operations facts operation =
    let mentions = Container_interface_registry.mentions in
    let support = List.filter (fun fact -> not (List.exists (fun other -> mentions other fact) operations)) facts in
    let rec close chosen =
      let wanted fact = not (List.memq fact chosen)
        && List.exists (fun constant -> List.exists (mentions constant) chosen) (defined fact) in
      match List.filter wanted support with
      | [] -> chosen
      | added -> close (chosen @ added) in
    let chosen = close (List.filter (mentions operation) facts) in
    List.filter (fun fact -> List.memq fact chosen) facts

  let register_datatype ~create environment ~name (spec : Container_interface_spec.t) ~facts = Environment.transaction environment (fun () ->
    let datatype = Datatype.datatype environment spec.datatype in
    let parameter,target_parameter,value_type,target_type = try
      let function_type,remaining = destruct_function_type (type_of spec.mapping) in
      let parameter,target_parameter = destruct_function_type function_type in
      let value_type,target_type = destruct_function_type remaining in
      parameter,target_parameter,value_type,target_type
      with Refusal.Refused _ -> Refusal.refuse "container: map must take one element function and one datatype value" in
    if not (is_type_variable parameter && is_type_variable target_parameter)
        || type_member target_parameter (type_variables value_type) then
      Refusal.refuse "container: map needs one independent source and target element type variable";
    let datatype = try Datatype.instantiate (type_match datatype.ty value_type []) datatype
      with Refusal.Refused _ -> Refusal.refuse "container: map must act on the named datatype" in
    if not (type_equal (substitute_types [target_parameter,to_type_variable parameter] value_type) target_type) then
      Refusal.refuse "container: map must change exactly its live parameter and preserve all fixed parameters";
    (match Container_interface_registry.find (Environment.container_interfaces environment) ~value_type ~parameter with
     | Some _ -> Refusal.refuse "container: a public interface is already registered for this datatype and live parameter"
     | None -> ());
    let relation_type = make_function_type (parameter,make_function_type (parameter,prop_type)) in
    let expected = make_function_type (relation_type,make_function_type (value_type,make_function_type (value_type,prop_type))) in
    let lifting = try instantiate (type_match (type_of spec.lifting) expected []) spec.lifting
      with Refusal.Refused _ -> Refusal.refuse "container: related must lift element relations between values of the named datatype" in
    let at_type role operation expected = try instantiate (type_match (type_of operation) expected []) operation
      with Refusal.Refused _ -> Refusal.refuse ("container: " ^ role ^ " must test elements of values of the named datatype") in
    let member = at_type "member" spec.member (make_function_type (parameter,make_function_type (value_type,prop_type)))
    and every = at_type "every" spec.every
        (make_function_type (make_function_type (parameter,prop_type),make_function_type (value_type,prop_type))) in
    let (equal_by,compare_by,total),facts = optional_operations spec ~value_type ~parameter ~target_parameter ~facts in
    let equations = equations_of ~operations:[spec.mapping;spec.lifting;spec.member;spec.every] facts in
    let entry = Container_interface_registry.make (Environment.signature environment) ~value_type ~parameter
        ~target_parameter ~mapping:spec.mapping ~map_equations:(equations spec.mapping) ~lifting
        ~related_equations:(equations spec.lifting) ~member ~member_equations:(equations spec.member) ~every
        ~every_equations:(equations spec.every) ~monotone:[] in
    let layer,(related_equations,member_equations,every_equations,related_monotone) =
      reconstruct ~create environment ~name ~parameter value_type entry in
    Environment.record_reconstruction environment (Registered_layer {value_type; parameter; layer});
    (* The optional operations at the target parameter of the layer's map,
       which the interface records. *)
    let retarget kind = Option.map (fun (operation : Container_interface_registry.operation) ->
      match Container_interface_registry.checked kind ~value_type ~parameter
              ~target_parameter:layer.mapping.target_parameter operation.constant with
      | Some constant -> Container_interface_registry.with_constant operation constant
      | None -> operation) in
    register_interface ?equal_by:(retarget Equal_by equal_by) ?compare_by:(retarget Compare_by compare_by)
      ?total:(retarget Total total) environment ~datatype ~parameter layer ~related_equations ~member_equations ~every_equations
      ~related_monotone:(Lazy.force related_monotone))

  let combine environment ~name (layers : t list) = Environment.transaction environment (fun () ->
    let generated role = Generated_name.internal role name in
    let rec combine index (layers : t list) = match layers with
      | [] -> invalid_arg "container: cannot combine an empty observation list"
      | [layer] -> {container=layer.container;mapping=layer.mapping;
          equations=layer.map_equations;related_equations=[];member_equations=[];tuple_equations=[]}
      | layer :: rest ->
          let rest = combine (index+1) rest in
          let product = Products.make environment ~name:(generated ("product_" ^ string_of_int index))
              layer.container rest.container in
          let mapping = Container_map.define environment ~name:(generated ("map_product_" ^ string_of_int index)) product.container in
          let equation = Container_map.product_equation ~tuple:(module Tuple) product mapping
              ~left:layer.mapping ~right:rest.mapping in
          let f = make_variable ("f",make_function_type (product.container.presentation.parameter,mapping.target_parameter)) in
          let value = make_variable ("value",product.container.presentation.value_type) in
          let pair = Tuple.mk_pair (Tuple.mk_fst value) (Tuple.mk_snd value) in
          let eta = Rewrite.pure_rewrite_conversion [Tuple.Product.pair_eta] pair in
          let mapped_eta = apply_to_term (make_application (mapping.constant,f)) (sym eta) in
          let equation = transitivity mapped_eta (specialise_list [f;Tuple.mk_fst value;Tuple.mk_snd value] equation) in
          let equation = generalise_list [f;value] equation in
          let related = Container_product.related_equation ~tuple:(module Tuple) ~target:mapping.target_parameter product in
          let member = Container_product.member_equation ~tuple:(module Tuple) product in
          {container=product.container;mapping;equations=equation :: layer.map_equations @ rest.equations;
           related_equations=related :: rest.related_equations;member_equations=member :: rest.member_equations;
           tuple_equations=equation :: rest.tuple_equations} in
    combine 0 layers)

  let product environment ~name (left : t) (right : t) = Environment.transaction environment (fun () ->
    let aggregate = combine environment ~name [left;right] in
    let c = aggregate.container.presentation in
    let relation = make_variable ("R",make_function_type (c.parameter,make_function_type (c.parameter,prop_type))) in
    let x = make_variable ("left",c.value_type) and y = make_variable ("right",c.value_type) in
    let lifted layer project = make_applications (layer.lifting,[relation;project x;project y])
        |> beta_normalise_conversion |> conclusion |> right_side in
    let public = make_conjunction (lifted left Tuple.mk_fst,lifted right Tuple.mk_snd) in
    let first,second = conjunct_pair (assumption public) in
    let preserve layer project part = modus_ponens (specialise_list [relation;project x;project y] layer.preserves) part in
    let semantic = conj (preserve left Tuple.mk_fst first) (preserve right Tuple.mk_snd second) in
    let homogeneous = instantiate_type_variables [c.parameter,to_type_variable aggregate.mapping.target_parameter]
        (Internal_error.head aggregate.related_equations) in
    let equivalence = specialise_list [relation;x;y] homogeneous in
    let preserved = equality_modus_ponens (sym equivalence) semantic in
    (* A product stores what either factor stores. *)
    let element = make_variable ("y",c.parameter) and value = make_variable ("value",c.value_type) in
    let predicate = make_variable ("P",predicate_type c.parameter) in
    let left_at = specialise_list [element;Tuple.mk_fst value] left.member_law
    and right_at = specialise_list [element;Tuple.mk_snd value] right.member_law in
    let factors = make_disjunction (left_side (conclusion left_at),left_side (conclusion right_at)) in
    let factors_law = application_congruence (apply_to_term (operator (operator factors)) left_at) right_at in
    let stored = specialise_list [element;value] (Internal_error.head aggregate.member_equations) in
    let member = normal (make_abstractions ([element;value],factors)) in
    let member_law = Conversion_proof.by_normal (member_statement c member)
        (generalise_list [element;value] (chain factors_law (sym stored))) in
    let every = normal (make_abstractions ([predicate;value],make_conjunction (
        make_applications (left.every,[predicate;Tuple.mk_fst value]),make_applications (right.every,[predicate;Tuple.mk_snd value])))) in
    let factor_members = instantiate_schema product_every [left.every;left.member;right.every;right.member]
        [every_member left;every_member right] in
    let every_member = Conversion_proof.by_normal (every_member_statement every member)
        (generalise_list [predicate;value] (specialise_list [predicate;Tuple.mk_fst value;Tuple.mk_snd value] factor_members)) in
    let every,every_law,member,member_law,every_rules = membership aggregate.container ~member ~member_law ~every
        ~every_member ~every_rules:(left.every_rules @ right.every_rules) in
    (* Related pairs have related components, at the map's target. *)
    let target = aggregate.mapping.target_parameter in
    let exact = Deferred.defer @@ fun () -> match relation_at left ~target,relation_at right ~target with
      | Error reason,_ | _,Error reason -> Error reason
      | Ok (_,left_law),Ok (_,right_law) ->
          let equation = Internal_error.head aggregate.related_equations in
          let variables,_ = strip_forall (conclusion equation) in
          let at law project = specialise_list (Internal_error.head variables :: List.map project (Internal_error.tail variables)) law in
          let left_at = at left_law Tuple.mk_fst and right_at = at right_law Tuple.mk_snd in
          let both = make_conjunction (left_side (conclusion left_at),left_side (conclusion right_at)) in
          Ok (relation_from aggregate.container ~target equation
                (application_congruence (apply_to_term (operator (operator both)) left_at) right_at)) in
    {container=aggregate.container;mapping=aggregate.mapping;map_equations=aggregate.equations;unfold_rules=[];
     rules=aggregate.equations @ left.rules @ right.rules;
     observation_rules=aggregate.tuple_equations @ left.observation_rules @ right.observation_rules;
     lifting=make_abstractions ([relation;x;y],public);
     preserves=generalise_list [relation;x;y] (discharge public preserved);
     components=[left;right];constructors=[Tuple.Product.pair_tm];every;every_law;member;member_law;every_rules;
     relation=exact})

  let function_ environment ~name ~domain (inner : t) = Environment.transaction environment (fun () ->
    let container = Container_function.make ~tuple:(module Tuple) (Environment.signature environment) ~domain inner.container in
    let mapping = Container_map.define environment ~name:(Generated_name.internal "map" name) container in
    let equation = Container_map.function_equation ~tuple:(module Tuple) container mapping ~component:inner.mapping in
    let c = container.presentation in
    let relation = make_variable ("R",make_function_type (c.parameter,make_function_type (c.parameter,prop_type))) in
    let left = make_variable ("left",c.value_type) and right = make_variable ("right",c.value_type) in
    let index = make_variable ("index",domain) in
    let at = make_applications (inner.lifting,[relation;make_application (left,index);make_application (right,index)]) in
    let public = make_forall (index,right_side (conclusion (beta_normalise_conversion at))) in
    let inner_preserves = specialise_list [relation;make_application (left,index);make_application (right,index)] inner.preserves in
    let preserved = modus_ponens inner_preserves (specialise index (assumption public)) in
    let equivalence = Container_function.related_equation ~tuple:(module Tuple) ~domain inner.container in
    let preserved = equality_modus_ponens (sym (specialise_list [relation;left;right] equivalence)) (generalise index preserved) in
    (* A function stores what any of its values stores. *)
    let y = make_variable ("y",c.parameter) and value = make_variable ("value",c.value_type) in
    let predicate = make_variable ("P",predicate_type c.parameter) in
    let at = specialise_list [y;make_application (value,index)] inner.member_law in
    let pointwise = make_exists (index,left_side (conclusion at)) in
    let pointwise_law = apply_to_term (operator pointwise) (abstraction_congruence index at) in
    let stored = specialise_list [y;value] (Container_function.member_equation ~tuple:(module Tuple) ~domain inner.container) in
    let member = normal (make_abstractions ([y;value],pointwise)) in
    let member_law = Conversion_proof.by_normal (member_statement c member)
        (generalise_list [y;value] (chain pointwise_law (sym stored))) in
    let every = normal (make_abstractions ([predicate;value],make_forall (index,
        make_applications (inner.every,[predicate;make_application (value,index)])))) in
    let pointwise_members = instantiate_schema function_every [inner.every;inner.member;value] [every_member inner] in
    let every_member = Conversion_proof.by_normal (every_member_statement every member)
        (generalise_list [predicate;value] (specialise predicate pointwise_members)) in
    let every,every_law,member,member_law,every_rules = membership container ~member ~member_law ~every
        ~every_member ~every_rules:inner.every_rules in
    (* Related functions have related values at every index. *)
    let target = mapping.target_parameter in
    let exact = Deferred.defer @@ fun () -> Result.map (fun (_,inner_law) ->
        let equation = Container_function.related_equation ~tuple:(module Tuple) ~target ~domain inner.container in
        let variables,_ = strip_forall (conclusion equation) in
        let r,l,r' = match variables with [r;l;r'] -> r,l,r' | _ -> assert false in
        let at = specialise_list [r;make_application (l,index);make_application (r',index)] inner_law in
        let pointwise = make_forall (index,left_side (conclusion at)) in
        relation_from container ~target equation (apply_to_term (operator pointwise) (abstraction_congruence index at)))
        (relation_at inner ~target) in
    {container;mapping;map_equations=equation :: inner.map_equations;unfold_rules=equation :: inner.unfold_rules;
     rules=equation :: inner.rules;observation_rules=equation :: inner.observation_rules;
     lifting=make_abstractions ([relation;left;right],public);
     preserves=generalise_list [relation;left;right] (discharge public preserved);
     components=[inner];constructors=[];every;every_law;member;member_law;every_rules;relation=exact})

  let compose environment ~name (outer : t) (inner : t) = Environment.transaction environment (fun () ->
    let signature = Environment.signature environment in
    let prepared = Container_composition.prepare ~tuple:(module Tuple) signature
        ~outer:outer.container ~mapping:outer.mapping ~inner:inner.container in
    let container = Container_composition.certify ~tuple:(module Tuple) signature prepared in
    let mapping = Container_map.define environment ~name:(Generated_name.internal "map" name) container in
    let equation = Container_composition.mapping_equation ~tuple:(module Tuple) prepared ~container ~mapping ~inner:inner.mapping in
    let variables,_ = strip_forall (conclusion equation) in
    let _,target = destruct_function_type (type_of (Internal_error.head variables)) in
    let a = outer.container.presentation and b = inner.container.presentation in
    let target_inner = substitute_types [target,to_type_variable b.parameter] b.value_type in
    let substitutions = [b.value_type,to_type_variable a.parameter;target_inner,to_type_variable outer.mapping.target_parameter] in
    let outer_rules = List.map (instantiate_type_variables substitutions) outer.map_equations in
    let c = container.presentation in
    let relation = make_variable ("R",make_function_type (c.parameter,make_function_type (c.parameter,prop_type))) in
    let left = make_variable ("left",c.value_type) and right = make_variable ("right",c.value_type) in
    let x = make_variable ("x",b.value_type) and y = make_variable ("y",b.value_type) in
    let public_inner = make_application (inner.lifting,relation) in
    let semantic_inner = make_abstractions ([x;y],Container.related b relation x y) in
    let public = make_applications (instantiate [b.value_type,to_type_variable a.parameter] outer.lifting,[public_inner;left;right])
        |> beta_normalise_conversion |> conclusion |> right_side in
    let normalize = Conversion_proof.beta_eta in
    let by_normal = Conversion_proof.by_conversion normalize in
    let preserves = specialise_list [public_inner;left;right] (instantiate_type_variables [b.value_type,to_type_variable a.parameter] outer.preserves) in
    let premise,_ = destruct_implication (conclusion preserves) in
    let semantic = modus_ponens preserves (by_normal premise (assumption public)) in
    let stronger = generalise_list [x;y] (specialise_list [relation;x;y] inner.preserves) in
    let source_outer = Container.instantiate [b.value_type,to_type_variable a.parameter] outer.container in
    let monotone = specialise_list [public_inner;semantic_inner;left;right] (Container.related_mono source_outer.presentation) in
    let premise,_ = destruct_implication (conclusion monotone) in
    let monotone = modus_ponens monotone (by_normal premise stronger) in
    let premise,_ = destruct_implication (conclusion monotone) in
    let semantic = modus_ponens monotone (by_normal premise semantic) in
    let preserves = specialise_list [relation;left;right] (Container_composition.relation_preserves ~tuple:(module Tuple) prepared) in
    let premise,_ = destruct_implication (conclusion preserves) in
    let preserves = modus_ponens preserves (by_normal premise semantic) in
    (* A composite stores what the nested values stored by its outer layer
       store, with the outer layer read at the inner value type. *)
    let at_inner = [b.value_type,to_type_variable a.parameter] in
    let outer_container = Container.instantiate at_inner outer.container in
    let outer_every = instantiate at_inner outer.every and outer_member = instantiate at_inner outer.member in
    let outer_member_law = instantiate_type_variables at_inner outer.member_law in
    let outer_every_member = every_member_at outer_container ~every:outer_every ~member:outer_member
        ~member_law:outer_member_law ~every_law:(instantiate_type_variables at_inner outer.every_law) in
    let y = make_variable ("y",b.parameter) and value = make_variable ("value",c.value_type) in
    let nested = make_variable ("nested",b.value_type) and predicate = make_variable ("P",predicate_type b.parameter) in
    let outer_at = specialise_list [nested;value] outer_member_law and inner_at = specialise_list [y;nested] inner.member_law in
    let fibre = make_conjunction (left_side (conclusion outer_at),left_side (conclusion inner_at)) in
    let fibre_law = application_congruence (apply_to_term (operator (operator fibre)) outer_at) inner_at in
    let fibres = make_exists (nested,fibre) in
    let fibres_law = apply_to_term (operator fibres) (abstraction_congruence nested fibre_law) in
    let stored = specialise_list [y;value] (Container_composition.member_equation ~tuple:(module Tuple) prepared) in
    let member = normal (make_abstractions ([y;value],fibres)) in
    let member_law = Conversion_proof.by_normal (member_statement c member)
        (generalise_list [y;value] (chain fibres_law (sym stored))) in
    let every = normal (make_abstractions ([predicate;value],
        make_applications (outer_every,[make_application (inner.every,predicate);value]))) in
    let every_member = Conversion_proof.by_normal (every_member_statement every member)
        (instantiate_schema composition_every [outer_every;outer_member;inner.every;inner.member]
           [outer_every_member;every_member inner]) in
    let every,every_law,member,member_law,every_rules = membership container ~member ~member_law ~every ~every_member
        ~every_rules:(List.map (instantiate_type_variables at_inner) outer.every_rules @ inner.every_rules) in
    (* Related composites are related by the outer relation through the
       inner one, at the map's target, both ways. *)
    let exact = Deferred.defer @@ fun () ->
      let target = mapping.target_parameter in
      let inner_target = substitute_types [target,to_type_variable b.parameter] b.value_type in
      match relation_at outer ~target:inner_target,relation_at inner ~target with
      | Error reason,_ | _,Error reason -> Error reason
      | Ok (_,outer_law),Ok (inner_relation,inner_law) ->
          let outer_law = instantiate_type_variables at_inner outer_law in
          let reflects = Container_composition.relation_reflects ~tuple:(module Tuple) ~target prepared
          and preserves = Container_composition.relation_preserves ~tuple:(module Tuple) ~target prepared in
          let variables,_ = strip_forall (conclusion reflects) in
          let equation = generalise_list variables (implication_antisymmetry_rule (specialise_list variables reflects)
                                                       (specialise_list variables preserves)) in
          let r,l,r' = match variables with
            | [r;l;r'] -> r,l,r'
            | _ -> Internal_error.violated "a composite relation law over other than a relation and two values" in
          let u = make_variable ("u",b.value_type) and w = make_variable ("w",inner_target) in
          let lifted = eta_reduce (normal (make_abstractions ([u;w],make_applications (inner_relation,[r;u;w])))) in
          let outer_at = specialise_list [lifted;l;r'] outer_law in
          let inner_law = conversion_rule beta_normalise_conversion inner_law in
          let agree = transitivity outer_at (then_conversion beta_normalise_conversion
                                               (Rewrite.pure_rewrite_conversion [inner_law]) (right_side (conclusion outer_at))) in
          Ok (relation_from container ~target equation agree) in
    {container;mapping;map_equations=equation :: outer_rules @ inner.map_equations;
     unfold_rules=[];
     rules=equation :: List.map (instantiate_type_variables substitutions) outer.rules @ inner.rules;
     observation_rules=equation :: List.map (instantiate_type_variables substitutions) outer.observation_rules
                       @ inner.observation_rules;
     lifting=make_abstractions ([relation;left;right],public);
     preserves=generalise_list [relation;left;right] (discharge public preserves);
     components=[inner];constructors=List.map (instantiate [b.value_type,to_type_variable a.parameter]) outer.constructors;
     every;every_law;member;member_law;every_rules;relation=exact})

  let rec create environment ~name ?(interface_name=name) ~parameter body = Environment.transaction environment (fun () ->
    let generated role = Generated_name.internal role name in
    let signature () = Environment.signature environment in
    let map container = Container_map.define environment ~name:(generated "map") container in
    let component role body =
      create environment ~name:(generated role) ~interface_name:(Ident.make (Ident.components interface_name @ [role]))
        ~parameter body in
    if type_equal body parameter then
      let container = Container.identity (signature ()) ~unit:Unit.unit_tm ~unit_unique:Unit.unit_unique ~parameter in
      let mapping = map container in
      let equation = Container_map.identity_equation container mapping in
      let lifting,preserves = from_equivalence container (Container.identity_related ~unit:Unit.unit_tm container) in
      let every,every_law,member,member_law,every_rules = identity_membership ~unit:Unit.unit_tm container in
      let target = mapping.target_parameter in
      let exact = Container.identity_related ~unit:Unit.unit_tm ~target container in
      let relation = relation_from container ~target exact (reflexive (right_side (snd (strip_forall (conclusion exact))))) in
      {container;mapping;map_equations=[equation];unfold_rules=[equation];rules=[equation];
       observation_rules=[equation];lifting;preserves;
       components=[];constructors=[];every;every_law;member;member_law;every_rules;relation=Deferred.settled (Ok relation)}
    else if not (type_member parameter (type_variables body)) then
      let container = Container.constant (signature ()) ~position_type:(type_of Unit.unit_tm) ~parameter body in
      let mapping = map container in
      let equation = Container_map.constant_equation mapping in
      let lifting,preserves = from_equivalence container (Container.constant_related container) in
      let every,every_law,member,member_law,every_rules = constant_membership container in
      let target = mapping.target_parameter in
      let exact = Container.constant_related ~target container in
      let relation = relation_from container ~target exact (reflexive (right_side (snd (strip_forall (conclusion exact))))) in
      {container;mapping;map_equations=[equation];unfold_rules=[equation];rules=[equation];
       observation_rules=[equation];lifting;preserves;
       components=[];constructors=[];every;every_law;member;member_law;every_rules;relation=Deferred.settled (Ok relation)}
    else match as_function_type body with
    | Some (domain,range) ->
        if type_member parameter (type_variables domain) then
          Refusal.refuse "container: an observation domain cannot contain the live parameter";
        function_ environment ~name ~domain (component "range" range)
    | None -> match (try Some (Tuple.dest_product_type body) with Refusal.Refused _ -> None) with
    | Some (left,right) -> product environment ~name (component "left" left) (component "right" right)
    | None ->
    let datatype_name,arguments = destruct_type body in
    let live_arguments = List.filter (fun argument -> type_member parameter (type_variables argument)) arguments in
    let nested_argument = List.find_opt (fun argument -> not (type_equal argument parameter)) live_arguments in
    let datatype () =
      let datatype = match Datatype.datatype_opt environment (Ident.of_string datatype_name) with
        | Some datatype -> datatype
        | None -> Refusal.refuse "container: the nested observation needs a certified datatype layer" in
      Datatype.instantiate (type_match datatype.ty body []) datatype in
    (* Fields holding the parameter under a function, a product or another
       datatype have certified layers of their own, and recursive children
       are the layer's holes; a datatype nested in containers reads them
       through its structural container. *)
    let polynomial () =
      let datatype = datatype () in
      let related_name = Ident.make (Ident.components interface_name @ ["related"]) in
      let field i j ty = component ("field_" ^ string_of_int i ^ "_" ^ string_of_int j) ty in
      if nested datatype then
        let fields = List.mapi (fun i (constructor : Datatype.constructor) -> List.mapi (fun j -> function
          | Datatype.Field ty when held_inside ~parameter ty -> Some (field i j ty)
          | Field _ | Rec | Nested _ -> None) constructor.arguments) datatype.constructors in
        recursive environment ~name ~related_name ~parameter ~fields datatype
      else if List.exists (fun (constructor : Datatype.constructor) -> List.mem Datatype.Rec constructor.arguments) datatype.constructors then
        let fields = List.mapi (fun i (constructor : Datatype.constructor) -> List.mapi (fun j -> function
          | Datatype.Field ty -> Some (field i j ty)
          | Rec -> None
          | Nested _ -> assert false) constructor.arguments) datatype.constructors in
        recursive_polynomial environment ~name ~related_name ~parameter datatype ~fields
      else
      let fields = List.mapi (fun i (constructor : Datatype.constructor) -> List.mapi (fun j -> function
        | Datatype.Field ty -> field i j ty
        | Rec | Nested _ -> assert false) constructor.arguments) datatype.constructors in
      polynomial environment ~name ~related_name ~parameter datatype ~fields in
    match nested_argument with
    | Some nested ->
        if not (List.for_all (type_equal nested) live_arguments) then polynomial () else
        let used = type_variables body in
        let rec fresh name =
          if List.exists (type_equal (make_type_variable name)) used then fresh (name ^ "'") else make_type_variable name in
        let outer_parameter = fresh "outer_layer" in
        let outer_body = make_type (signature ()) (datatype_name,
            List.map (fun argument -> if type_equal argument nested then outer_parameter else argument) arguments) in
        let outer = create environment ~name:(generated "outer") ~parameter:outer_parameter
            ~interface_name:(Ident.make (Ident.components interface_name @ ["outer"])) outer_body in
        compose environment ~name outer (component "inner" nested)
    | None ->
    match registered_with ~create:(fun environment ~name ~parameter body -> create environment ~name ~parameter body)
            environment ~name ~parameter body with
    | Some layer -> layer
    | None ->
    let datatype = datatype () in
    let composite_fields = List.exists (fun (constructor : Datatype.constructor) -> List.exists (function
      | Datatype.Field ty -> type_member parameter (type_variables ty) && not (type_equal ty parameter)
      | Rec | Nested _ -> false) constructor.arguments) datatype.constructors in
    if composite_fields then polynomial ()
    else if nested datatype
         || List.exists (fun (constructor : Datatype.constructor) -> List.mem Datatype.Rec constructor.arguments) datatype.constructors then
      recursive environment ~name ~related_name:(Ident.make (Ident.components interface_name @ ["related"])) ~parameter datatype
    else
    let layer = Layers.prepare environment ~name:(generated "container") ~parameter datatype in
    let container = Layers.certify (signature ()) layer in
    let mapping = map container in
    let map_equations = Container_map.datatype_equations layer mapping in
    let relation = make_variable ("R",make_function_type (parameter,make_function_type (parameter,prop_type))) in
    let left = make_variable ("left",container.presentation.value_type)
    and right = make_variable ("right",container.presentation.value_type) in
    let lifting = make_abstractions ([relation;left;right],Container_datatype.related layer relation left right) in
    let every,every_law,member,member_law,every_rules = datatype_membership layer container in
    {container;mapping;map_equations;unfold_rules=map_equations;rules=map_equations @ layer.equations @ layer.position_rules;
     observation_rules=map_equations;
     lifting;preserves=Container_datatype.relation_preserves layer;components=[];
     constructors=List.map (fun (constructor : Datatype.constructor) -> constructor.constant) datatype.constructors;
     every;every_law;member;member_law;every_rules;
     relation=Deferred.settled (Error "the relation lift of a datatype without a registered interface is not proved exact")})

  let registered environment = registered_with ~create:(fun environment ~name ~parameter body -> create environment ~name ~parameter body) environment

  let register environment ~name (spec : Container_interface_spec.t) ~facts =
    match spec.invariance with
    | Some invariance -> register_comprehension ~create:(fun environment ~name ~parameter body -> create environment ~name ~parameter body) environment ~name spec ~facts invariance
    | None -> register_datatype ~create:(fun environment ~name ~parameter body -> create environment ~name ~parameter body) environment ~name spec ~facts
end
