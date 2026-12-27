[@@@warning "+4"]

open Kernel

(* {1 Types and terms} *)

let function_type (domain, codomain) = Syntax.make_function_type (domain, codomain)

let arrows domains codomain = List.fold_right (fun domain ty -> function_type (domain, ty)) domains codomain

let relation_type (source, target) = arrows [ source; target ] prop_type

let function_parts ty = match Syntax.as_function_type ty with
  | Some parts -> Some parts
  | None -> None

let occurs parameter ty = List.exists (type_equal parameter) (type_variables ty)

let subscripts = [| "₀"; "₁"; "₂"; "₃"; "₄"; "₅"; "₆"; "₇"; "₈"; "₉" |]

(* [base] when there is one live parameter, and [base₁], [base₂], … for the
   parameters in order when there are several. *)
let indexed base count index =
  if count = 1 then base
  else base ^ String.concat "" (List.map (fun digit -> subscripts.(Char.code digit - Char.code '0'))
                                  (List.of_seq (String.to_seq (string_of_int (index + 1)))))

let greek = [ "α"; "β"; "γ"; "δ"; "ε"; "ζ"; "η"; "θ"; "ι"; "κ"; "μ"; "ν"; "ξ"; "π"; "ρ"; "σ"; "τ"; "υ"; "φ"; "χ"; "ψ"; "ω" ]

(* [count] type variables named apart from [avoid], from the Greek letters
   first. *)
let fresh_types ~avoid count =
  let taken = List.map Syntax.destruct_type_variable (List.filter is_type_variable avoid) in
  let rec choose chosen candidates count =
    if count = 0 then List.rev chosen
    else match candidates with
      | name :: rest when List.mem name taken -> choose chosen rest count
      | name :: rest -> choose (make_type_variable name :: chosen) rest (count - 1)
      | [] ->
          let renamed = Syntax.rename_type_variables_apart ~avoid:(avoid @ chosen)
              (List.init count (fun _ -> make_type_variable "α")) in
          List.rev chosen @ List.map fst renamed in
  choose [] greek count

(* A polymorphic constant at the instance of its type that the arguments
   fix, applied to them; [result] completes the type when the arguments
   leave part of it open. *)
let apply_at constant ~result arguments =
  Syntax.make_applications (Syntax.at_type constant (arrows (List.map type_of arguments) result), arguments)

(* {1 The live parameters of a datatype}

   A field type is analysed against the live parameters: a parameter itself,
   the codomain of a function type whose domain mentions no live parameter,
   the Prelude's product, a type with a certified container in a parameter,
   a chain of unary datatypes with structural maps, and the datatype
   itself. *)

let map_handler = "structural_map"

(* The maps and laws of ordinary fields come from earlier derivations,
   including those adopting an existing operation. They need no certificate
   for recursive occurrences of the datatype being declared. *)
type layer = { owner : Ident.t; mapping : term; identities : thm; composition : thm }

let rec layers registry ty =
  if is_type_variable ty then Some (ty, [])
  else match Syntax.destruct_type ty with
    | name, [ argument ] ->
        let ( let* ) = Option.bind in
        let* parameter, inner = layers registry argument in
        let owner = Ident.of_string name in
        let* _, result = Derivation_registry.made_by registry ~handler:map_handler ~datatype:owner in
        let* mapping = List.assoc_opt "map" result.operations in
        let* identities = List.assoc_opt "map_identity" result.laws in
        let* composition = List.assoc_opt "map_compose" result.laws in
        Some (parameter, { owner; mapping; identities; composition } :: inner)
    | _, _ -> None

(* How a field that is neither a parameter, a function nor a product holds
   a parameter: through a certified container whose hole is the parameter,
   as [list α] holds [α], or, for a map alone, through a chain of earlier
   structural maps. *)
type holding =
  | Layered of layer list
  | Contained_in of Datatype_registry.nesting

type shape =
  | Fixed  (** No live parameter occurs. *)
  | Element of int * layer list  (** A live parameter, with its enclosing maps outermost first. *)
  | Contained of int * Datatype_registry.nesting
      (** A live parameter stored in a certified container, the field's
          type with the parameter for its hole. *)
  | Recursive
  | Function of simple_type * shape  (** The domain, and the codomain's shape. *)
  | Pair of shape * shape
  | Nested of Datatype_registry.nesting
      (** The datatype stored in a certified container, whose body mentions
          no live parameter. *)

type layout = {
  datatype : Datatype.t;
  tuple : (module Tuple.S);
  live : simple_type list;  (** The live parameters, in declared order. *)
  fields : (Datatype.constructor * shape list) list;
  maps : layer list;  (** Distinct maps of ordinary fields. *)
}

let product_factors (module T : Tuple.S) ty = match T.dest_product_type ty with
  | factors -> Some factors
  | exception Refusal.Refused _ -> None

(* Whether every occurrence of [parameter] in [ty] is covariant in the sense
   above. *)
let rec covariant through tuple parameter ty =
  not (occurs parameter ty) || type_equal ty parameter
  || (match function_parts ty with
      | Some (domain, codomain) -> not (occurs parameter domain) && covariant through tuple parameter codomain
      | None ->
          (match product_factors tuple ty with
           | Some (left, right) -> covariant through tuple parameter left && covariant through tuple parameter right
           | None -> (match through ty with
               | Some (holder, _) -> type_equal holder parameter
               | None -> false)))

let rec shape through tuple live ty =
  if not (List.exists (fun parameter -> occurs parameter ty) live) then Fixed
  else match List.find_index (type_equal ty) live with
    | Some index -> Element (index, [])
    | None ->
        (match function_parts ty with
         | Some (domain, codomain) -> Function (domain, shape through tuple live codomain)
         | None ->
             (match product_factors tuple ty with
              | Some (left, right) -> Pair (shape through tuple live left, shape through tuple live right)
              | None ->
                  let parameter, holding = Internal_error.expected "a covariant field" (through ty) in
                  let index = Internal_error.expected "a live parameter" (List.find_index (type_equal parameter) live) in
                  (match holding with
                   | Layered maps -> Element (index, maps)
                   | Contained_in nesting -> Contained (index, nesting))))

let rec field_maps = function
  | Element (_, maps) -> maps
  | Pair (left, right) -> field_maps left @ field_maps right
  | Function (_, result) -> field_maps result
  | Fixed | Recursive | Nested _ | Contained _ -> []

let field_types (constructor : Datatype.constructor) =
  List.filter_map (function Datatype.Field ty -> Some ty | Datatype.Rec | Datatype.Nested _ -> None) constructor.arguments

(* The bodies of the containers the datatype is stored in. A parameter
   occurring in one is fixed: the container's map transforms only the
   datatype it stores. *)
let nested_bodies (datatype : Datatype.t) =
  List.concat_map (fun (constructor : Datatype.constructor) ->
      List.filter_map (function Datatype.Nested (nesting : Datatype_registry.nesting) -> Some nesting.body
                              | Datatype.Rec | Datatype.Field _ -> None) constructor.arguments)
    datatype.constructors

let layout through tuple (datatype : Datatype.t) =
  let parameters = snd (Syntax.destruct_type datatype.ty) in
  let fields = List.concat_map field_types datatype.constructors in
  let bodies = nested_bodies datatype in
  let live = List.filter (fun parameter -> List.for_all (covariant through tuple parameter) fields
                                           && not (List.exists (occurs parameter) bodies)) parameters in
  let shapes (constructor : Datatype.constructor) =
    constructor, List.map (function
        | Datatype.Rec -> Recursive
        | Datatype.Nested nesting -> Nested nesting
        | Datatype.Field ty -> shape through tuple live ty) constructor.arguments in
  let fields = List.map shapes datatype.constructors in
  let maps = List.concat_map (fun (_, fields) -> List.concat_map field_maps fields) fields
             |> List.sort_uniq (fun a b -> Ident.compare a.owner b.owner) in
  { datatype; tuple; live; fields; maps }

let count layout = List.length layout.live

(* The datatype with its live parameters replaced by [types]. *)
let substitution layout types = List.combine types (List.map to_type_variable layout.live)

let datatype_at layout types = substitute_types (substitution layout types) layout.datatype.ty

(* {1 Vocabulary} *)

module Map_vocabulary = struct
  type t = { identity : term; compose : term; identity_rule : thm; compose_rule : thm }

  let encode vocabulary : Derivation_registry.bindings =
    { Derivation_registry.terms = [ "identity", vocabulary.identity; "compose", vocabulary.compose ];
      facts = [ "identity", vocabulary.identity_rule; "compose", vocabulary.compose_rule ] }

  let decode registration =
    let term = Derivation_registry.term registration and fact = Derivation_registry.fact registration in
    { identity = term "identity"; compose = term "compose";
      identity_rule = fact "identity"; compose_rule = fact "compose" }

  let rules vocabulary = [ vocabulary.identity_rule; vocabulary.compose_rule ]
end

module Related_vocabulary = struct
  type t = {
    identity : term;
    compose : term;
    converse : term;
    identity_rule : thm;
    compose_rule : thm;
    converse_rule : thm;
  }

  let encode vocabulary : Derivation_registry.bindings =
    { Derivation_registry.terms = [ "identity", vocabulary.identity; "compose", vocabulary.compose; "converse", vocabulary.converse ];
      facts = [ "identity", vocabulary.identity_rule; "compose", vocabulary.compose_rule; "converse", vocabulary.converse_rule ] }

  let decode registration =
    let term = Derivation_registry.term registration and fact = Derivation_registry.fact registration in
    { identity = term "identity"; compose = term "compose"; converse = term "converse";
      identity_rule = fact "identity"; compose_rule = fact "compose"; converse_rule = fact "converse" }

  let rules vocabulary = [ vocabulary.identity_rule; vocabulary.compose_rule; vocabulary.converse_rule ]
end

(* {1 Operations made at the datatype}

   Each derivation records its constants at the types it defined them, and
   the conjunction of their equations as [simps]. *)

type operations = {
  map : (term * thm * Map_vocabulary.t) option;
  member : (term list * thm) option;
  every : (term list * thm) option;
  related : (term * thm * Related_vocabulary.t) option;
}

let member_handler = "structural_member"
let every_handler = "structural_every"
let related_handler = "structural_related"

let earlier environment name =
  let made handler = Derivation_registry.made_by (Environment.derivations environment) ~handler ~datatype:name in
  let simps (result : Derivation_registry.result) = List.assoc "simps" result.laws in
  let single handler role decode =
    Option.map (fun ((registration : Derivation_registry.registration), (result : Derivation_registry.result)) ->
        List.assoc role result.operations, simps result, decode registration) (made handler) in
  let several handler =
    Option.map (fun (_, (result : Derivation_registry.result)) -> List.map snd result.operations, simps result)
      (made handler) in
  { map = single map_handler "map" Map_vocabulary.decode; member = several member_handler; every = several every_handler;
    related = single related_handler "related" Related_vocabulary.decode }

(* {1 Instances of the operations} *)

let map_at map layout sources targets =
  Syntax.at_type map (arrows (List.map2 (fun a b -> function_type (a, b)) sources targets)
                        (function_type (datatype_at layout sources, datatype_at layout targets)))

let member_at member layout index types =
  Syntax.at_type member (arrows [ Internal_error.nth types index; datatype_at layout types ] prop_type)

let every_at every layout index types =
  Syntax.at_type every (arrows [ function_type (Internal_error.nth types index, prop_type); datatype_at layout types ] prop_type)

let related_at related layout sources targets =
  Syntax.at_type related (arrows (List.map2 (fun a b -> relation_type (a, b)) sources targets)
                            (relation_type (datatype_at layout sources, datatype_at layout targets)))

(* The public operations of a container a field stores the datatype in,
   with the datatype at [element] in its hole and, for the map, [target]
   the type of the images. *)
let nested_map (nesting : Datatype_registry.nesting) element target =
  instantiate [ element, to_type_variable nesting.hole; target, to_type_variable nesting.target ] nesting.map

let nested_member (nesting : Datatype_registry.nesting) element =
  instantiate [ element, to_type_variable nesting.hole ] nesting.member

let nested_every (nesting : Datatype_registry.nesting) element =
  instantiate [ element, to_type_variable nesting.hole ] nesting.every

(* The public relation lift of such a container, from the datatype at
   [element] to it at [target]; a container without one has been refused. *)
let nested_relation (nesting : Datatype_registry.nesting) =
  match nesting.relation with
  | Ok relation -> relation
  | Error _ -> Internal_error.violated "a relation lift through a container without an exact one"

let nested_related (nesting : Datatype_registry.nesting) element target =
  instantiate [ element, to_type_variable nesting.hole; target, to_type_variable nesting.target ]
    (nested_relation nesting).related

(* A public operation of such a container applied to [arguments]. A
   composite container's operations are abstractions, as [λf. map (map f)]
   for lists of lists, so the application is beta-reduced: a recursive
   call passed to them is then complete or passed whole to a map, as
   [map (map (T.map f)) ts]. *)
let nested_apply operation arguments =
  Syntax.right_side (conclusion (Conversion.beta_normalise_conversion (Syntax.make_applications (operation, arguments))))

(* Whether the public map of a container whose operations stay applied to
   the stored value applies its function to a part of what it stores, as
   [map (λp. (fst p, f (snd p)))] does for [list (ν × ρ)], rather than
   passing it whole to a map, as [map (map f)] does for lists of lists. The
   laws of such a map are not rewrite rules, since matching does not find
   the function applied to the projection, so none of the laws of a derived
   operation could be proved through it. A product or a function space,
   whose operations reduce, has its laws stated reduced. *)
let applies_to_parts (nesting : Datatype_registry.nesting) =
  let function_ = make_variable ("function", Syntax.make_function_type (nesting.hole, nesting.target)) in
  let map = nested_map nesting nesting.hole nesting.target in
  let value_type = fst (Syntax.destruct_function_type (snd (Syntax.destruct_function_type (type_of map)))) in
  let mapped = nested_apply map [ function_; make_variable ("value", value_type) ] in
  (* Only an application applies the function. *)
  let[@warning "-4"] rec applied term = match term with
    | Application (operator, operand, _) -> Kernel.alpha_equal operator function_ || applied operator || applied operand
    | Abstraction (_, body, _) -> applied body
    | _ -> false in
  applied mapped

(* The containers the datatype is stored in. *)
let stored layout =
  List.concat_map (fun (_, shapes) -> List.filter_map (function
      | Nested nesting -> Some nesting
      | Fixed | Element _ | Contained _ | Recursive | Function _ | Pair _ -> None) shapes) layout.fields

(* The containers the fields store live parameters in. *)
let holding layout =
  let rec contained = function
    | Contained (_, nesting) -> [ nesting ]
    | Pair (left, right) -> contained left @ contained right
    | Function (_, result) -> contained result
    | Fixed | Element _ | Recursive | Nested _ -> [] in
  List.concat_map (fun (_, shapes) -> List.concat_map contained shapes) layout.fields

(* Whether two containers are one type up to the name of the hole. *)
let same_container (nesting : Datatype_registry.nesting) (other : Datatype_registry.nesting) =
  let hole = Internal_error.head (fresh_types ~avoid:(type_variables nesting.body @ type_variables other.body) 1) in
  type_equal (substitute_types [ hole, to_type_variable nesting.hole ] nesting.body)
    (substitute_types [ hole, to_type_variable other.hole ] other.body)

(* The containers the datatype or its parameters are stored in, each
   once: their laws are those of any of them. *)
let nestings layout =
  List.fold_left (fun found nesting ->
      if List.exists (same_container nesting) found then found else found @ [ nesting ]) []
    (stored layout @ holding layout)

(* Whether a container's operations reduce to its structure when applied,
   as a product's universal predicate [λP p. P (fst p) ∧ P (snd p)] does,
   where a list's stays applied to the value, as [all P value]. The laws
   of such a container are stated reduced: the simplifier sees through
   its operations without them, and they are no rewrite rules, as the
   universal predicate's [P (fst v) ∧ P (snd v) ⇔ (∀x. x = fst v ∨ x =
   snd v ⇒ P x)], whose right side simplifies back to its left. *)
let reduces (nesting : Datatype_registry.nesting) =
  let every = nesting.every in
  match Syntax.destruct_function_type (type_of every) with
  | predicate_type, rest ->
      let value_type = fst (Syntax.destruct_function_type rest) in
      let predicate = make_variable ("P", predicate_type) in
      let value = variant [ predicate ] (make_variable ("value", value_type)) in
      (match Syntax.as_application (nested_apply every [ predicate; value ]) with
       | Some (_, last) -> not (Kernel.alpha_equal last value)
       | None -> true)

(* The laws of those containers' public operations that simplification
   uses, and those that search applies. *)
let nested_rewrites layout =
  List.concat_map (fun (nesting : Datatype_registry.nesting) ->
      if reduces nesting then [] else
      [ nesting.identity; nesting.composition; nesting.member_map; nesting.every_member ]
      @ (match nesting.relation with
          | Ok relation -> [ relation.related_equality; relation.related_map_left; relation.related_map_right ]
          | Error _ -> [])) (nestings layout)

(* [⊢ ∀f value. (∀x. member x value ⇒ f x = x) ⇒ map f value = value],
   from the congruence and identity laws. *)
let fixing (nesting : Datatype_registry.nesting) =
  let congruence = instantiate_type_variables [ nesting.hole, to_type_variable nesting.target ] nesting.congruence in
  match fst (Syntax.strip_forall (conclusion congruence)) with
  | [ f; g; value ] ->
      let x = variant [ f; g; value ] (make_variable ("x", nesting.hole)) in
      let instance = Conversion.conversion_rule Conversion.beta_normalise_conversion
          (Logic.specialise_list [ f; make_abstraction (x, x); value ] congruence) in
      let premise, _ = Syntax.destruct_implication (conclusion instance) in
      Logic.generalise_list [ f; value ]
        (Logic.discharge premise (Kernel.transitivity (Logic.undischarge instance)
                                    (Logic.specialise value nesting.identity)))
  | _ -> Internal_error.violated "a congruence law over other than two functions and a value"

(* [⊢ ∀R S v v' w w'. v = v' ⇒ w = w' ⇒ (∀x y. member x v' ⇒ member y w' ⇒
   R x y = S x y) ⇒ related R v w = related S v' w'], the congruence rule the
   simplifier descends through the relation lift by, from the law that the
   lift depends only on the relation at the members: the values are
   simplified first, and the relation then at members of each, so that a
   nested induction hypothesis about either value rewrites under the lift.
   [None] for a lift whose law is stated reduced. *)
let related_congruence (nesting : Datatype_registry.nesting) =
  let mono = (nested_relation nesting).related_mono_member in
  match fst (Syntax.strip_forall (conclusion mono)) with
  | [ r; s; left; right ] as variables ->
      let left' = variant variables (make_variable ("v", type_of left)) in
      let right' = variant (left' :: variables) (make_variable ("w", type_of right)) in
      let monotone first second = Logic.specialise_list [ first; second; left'; right' ] mono in
      let pointwise, _ = Syntax.destruct_implication (conclusion (monotone r s)) in
      let (x, y), first_member, second_member = match Syntax.strip_forall pointwise with
        | [ x; y ], body ->
            let first_member, rest = Syntax.destruct_implication body in
            (x, y), first_member, fst (Syntax.destruct_implication rest)
        | _ -> Internal_error.violated "a monotonicity law over other than two members" in
      let related_at relation = Syntax.make_applications (relation, [ x; y ]) in
      let agree = Syntax.make_iterated_forall ([ x; y ], Syntax.make_implication (first_member,
          Syntax.make_implication (second_member, Syntax.make_equation (related_at r, related_at s)))) in
      let at_members = Logic.undischarge (Logic.undischarge
                                            (Logic.specialise_list [ x; y ] (Conversion.assumption agree))) in
      let implied agreement first =
        let holds = Conversion.assumption (related_at first) in
        Logic.generalise_list [ x; y ] (Logic.discharge first_member (Logic.discharge second_member
            (Logic.discharge (related_at first) (equality_modus_ponens agreement holds)))) in
      let same = Logic.implication_antisymmetry_rule
          (Logic.modus_ponens (monotone r s) (implied at_members r))
          (Logic.modus_ponens (monotone s r) (implied (Conversion.sym at_members) s)) in
      let values = Syntax.make_equation (left, left') and others = Syntax.make_equation (right, right') in
      (* A lift that the law states applied to the values, as
         [related (related R) v w] for lists of lists; a product's lift
         is an abstraction whose application the law states reduced, as
         [R (fst v) (fst w) ∧ R (snd v) (snd w)], through which the
         simplifier descends without a congruence rule. *)
      let applied_to_values = match Syntax.as_application (Syntax.left_side (conclusion same)) with
        | Some (partial, last) when Kernel.alpha_equal last right' ->
            (match Syntax.as_application partial with
             | Some (lift, first) when Kernel.alpha_equal first left' && not (is_free_in left' lift || is_free_in right' lift) ->
                 Some lift
             | _ -> None)
        | _ -> None in
      Option.map (fun lift ->
          let replaced = application_congruence
              (application_congruence (Conversion.reflexive lift) (Conversion.assumption values))
              (Conversion.assumption others) in
          Logic.generalise_list [ r; s; left; left'; right; right' ]
            (Logic.discharge values (Logic.discharge others (Logic.discharge agree (transitivity replaced same)))))
        applied_to_values
  | _ -> Internal_error.violated "a monotonicity law over other than two relations and two values"

(* [⊢ ∀R value other. related R value other ⇒ related (λy x. R x y) other
   value], the converse law as a rule for search: the simplifier cannot use
   it, as each side is an instance of the other. *)
let converse_rule (relation : Datatype_registry.relation) =
  let variables, _ = Syntax.strip_forall (conclusion relation.related_converse) in
  Logic.generalise_list variables
    (snd (Logic.equality_implication_rule (Logic.specialise_list variables relation.related_converse)))

(* [⊢ ∀R S T v w u. related R v w ⇒ related S w u ⇒ (∀x y z. member x v ⇒
   R x y ⇒ S y z ⇒ T x z) ⇒ related T v u], the composite law with the
   relation weakened at the members, as a rule for search: a nested
   induction hypothesis about composites is of the guard's form. *)
let compose_rule (nesting : Datatype_registry.nesting) =
  let relation = nested_relation nesting in
  let compose = relation.related_compose in
  match fst (Syntax.strip_forall (conclusion compose)) with
  | [ r; s; v; w; u ] as variables ->
      let _, final = Syntax.destruct_function_type (type_of s) in
      let final, _ = Syntax.destruct_function_type final in
      let composed = Logic.undischarge (Logic.undischarge (Logic.specialise_list variables compose)) in
      (* The composite relation is built rather than read off the law: a
         composite container's lift is an abstraction, which the law
         states applied and beta-reduced. *)
      let x = variant variables (make_variable ("x", nesting.hole))
      and z = variant variables (make_variable ("z", final)) in
      let y = variant (x :: z :: variables) (make_variable ("y", nesting.target)) in
      let composite = Syntax.make_abstractions ([ x; z ], Syntax.make_exists (y, Syntax.make_conjunction (
          Syntax.make_applications (r, [ x; y ]), Syntax.make_applications (s, [ y; z ])))) in
      let t = variant variables (make_variable ("T", type_of composite)) in
      let mono = instantiate_type_variables [ final, to_type_variable nesting.target ] relation.related_mono_member in
      let mono = Conversion.beta_rule (Logic.specialise_list [ composite; t; v; u ] mono) in
      let guard, _ = Syntax.destruct_implication (conclusion mono) in
      let (x, z), first_member, second_member, through = match Syntax.strip_forall guard with
        | [ x; z ], body ->
            let first_member, rest = Syntax.destruct_implication body in
            let second_member, rest = Syntax.destruct_implication rest in
            (x, z), first_member, second_member, fst (Syntax.destruct_implication rest)
        | _ -> Internal_error.violated "a monotonicity law over other than two members" in
      let y, both = Syntax.destruct_exists through in
      let y' = variant (t :: x :: z :: variables) y in
      let both = substitute [ y', to_variable y ] both in
      let first, second = Syntax.destruct_conjunction both in
      let weakened = Syntax.make_iterated_forall ([ x; y'; z ], Syntax.make_implication (first_member,
          Syntax.make_implication (first, Syntax.make_implication (second, Syntax.make_applications (t, [ x; z ]))))) in
      let held, next = Logic.conjunct_pair (Conversion.assumption both) in
      let at = Logic.modus_ponens (Logic.modus_ponens (Logic.modus_ponens
          (Logic.specialise_list [ x; y'; z ] (Conversion.assumption weakened)) (Conversion.assumption first_member))
          held) next in
      let pointwise = Logic.generalise_list [ x; z ] (Logic.discharge first_member (Logic.discharge second_member
          (Logic.discharge through (Logic.choose y' (Conversion.assumption through) at)))) in
      let lifted = Logic.modus_ponens (Logic.modus_ponens mono pointwise) composed in
      let first_lifted, second_lifted = match Syntax.strip_implications (conclusion (Logic.specialise_list variables compose)) with
        | [ first; second ], _ -> first, second
        | _ -> Internal_error.violated "a composite law over other than two lifts" in
      Logic.generalise_list [ r; s; t; v; w; u ]
        (Logic.discharge first_lifted (Logic.discharge second_lifted (Logic.discharge weakened lifted)))
  | _ -> Internal_error.violated "a composite law over other than two relations and three values"

(* [⊢ ∀Q v. (∀x. member x v ⇒ Q x x) ⇒ related Q v v], from the lift of
   equality and its dependence on the members only, as a rule for search. *)
let reflexive_rule (nesting : Datatype_registry.nesting) =
  let relation = nested_relation nesting in
  let homogeneous = instantiate_type_variables [ nesting.hole, to_type_variable nesting.target ] in
  match Syntax.strip_forall (conclusion relation.related_equality) with
  | [ v; v' ], _ ->
      (* Built rather than read off the law, as for [compose_rule]. *)
      let a = make_variable ("a", nesting.hole) in
      let b = variant [ a ] (make_variable ("b", nesting.hole)) in
      let identity = Syntax.make_abstractions ([ a; b ], Syntax.make_equation (a, b)) in
      let q = variant [ v; v' ] (make_variable ("Q", type_of identity)) in
      let equal = equality_modus_ponens
          (Conversion.sym (Logic.specialise_list [ v; v ] relation.related_equality)) (Conversion.reflexive v) in
      let mono = Conversion.beta_rule (Logic.specialise_list [ identity; q; v; v ]
                                         (homogeneous relation.related_mono_member)) in
      let guard, _ = Syntax.destruct_implication (conclusion mono) in
      (match Syntax.strip_forall guard with
       | [ x; y ], guarded ->
           let first_member, rest = Syntax.destruct_implication guarded in
           let second_member, rest = Syntax.destruct_implication rest in
           let same, _ = Syntax.destruct_implication rest in
           let reflexive = Syntax.make_forall (x, Syntax.make_implication (
               first_member, Syntax.make_applications (q, [ x; x ]))) in
           let at = Logic.modus_ponens (Logic.specialise x (Conversion.assumption reflexive))
               (Conversion.assumption first_member) in
           let moved = equality_modus_ponens
               (application_congruence (Conversion.reflexive (make_application (q, x))) (Conversion.assumption same)) at in
           let pointwise = Logic.generalise_list [ x; y ] (Logic.discharge first_member
               (Logic.discharge second_member (Logic.discharge same moved))) in
           Logic.generalise_list [ q; v ]
             (Logic.discharge reflexive (Logic.modus_ponens (Logic.modus_ponens mono pointwise) equal))
       | _ -> Internal_error.violated "a monotonicity law over other than two members")
  | _ -> Internal_error.violated "an equality law over other than two values"

(* The member law of each container's relation lift, used forwards: a
   member of a related value has a related counterpart in the other. *)
let nested_dests layout =
  List.filter_map (fun (nesting : Datatype_registry.nesting) ->
      Option.map (fun (relation : Datatype_registry.relation) -> relation.related_member) (Result.to_option nesting.relation))
    (nestings layout)

let nested_congruences layout =
  List.filter_map (fun (nesting : Datatype_registry.nesting) ->
      Option.bind (Result.to_option nesting.relation) (fun _ -> related_congruence nesting)) (nestings layout)

let nested_rules layout =
  List.concat_map (fun (nesting : Datatype_registry.nesting) ->
      [ nesting.congruence; fixing nesting ]
      @ (match nesting.relation with
          | Ok relation -> [ relation.related_mono_member; relation.related_member; converse_rule relation; compose_rule nesting;
                              reflexive_rule nesting ]
          | Error _ -> [])) (nestings layout)

let identity_at vocabulary ty = Syntax.at_type vocabulary.Map_vocabulary.identity (function_type (ty, ty))

let compose vocabulary outer inner =
  let _, result = Syntax.destruct_function_type (type_of outer) in
  let domain, _ = Syntax.destruct_function_type (type_of inner) in
  apply_at vocabulary.Map_vocabulary.compose ~result:(function_type (domain, result)) [ outer; inner ]

let relation_identity_at vocabulary ty = Syntax.at_type vocabulary.Related_vocabulary.identity (relation_type (ty, ty))

let relation_compose vocabulary first second =
  let source, _ = Syntax.destruct_function_type (type_of first) in
  let _, rest = Syntax.destruct_function_type (type_of second) in
  let target, _ = Syntax.destruct_function_type rest in
  apply_at vocabulary.Related_vocabulary.compose ~result:(relation_type (source, target)) [ first; second ]

let converse vocabulary relation =
  let source, rest = Syntax.destruct_function_type (type_of relation) in
  let target, _ = Syntax.destruct_function_type rest in
  apply_at vocabulary.Related_vocabulary.converse ~result:(relation_type (target, source)) [ relation ]

(* {1 Proof} *)

(* Simplification with [rules], the Prelude's product laws and the
   datatype's injectivity, distinctness and case equations, splitting a case
   analysis of the datatype. *)
let simpset layout rules =
  let datatype = layout.datatype in
  let (module T : Tuple.S) = layout.tuple in
  let rules = rules @ nested_rewrites layout @ T.rewrites @ [ T.Product.pair_eta ] @ datatype.injective
              @ Datatype.distinct datatype
              @ datatype.eliminator.equations in
  Simp.addsplits (Simp.addcongs (Simp.addsimps Simp.basic_ss rules) (nested_congruences layout))
    [ Simp.mk_split datatype.cases ]

(* Induction on the goal's leading variable, leaving a goal for each
   constructor with its fields fixed and, when [assume] holds, the
   hypotheses of its recursive fields assumed: without them, case analysis. *)
let cases layout ~assume =
  let open Tactics in
  let case (constructor : Datatype.constructor) =
    every (List.map (fun _ -> gen_tac) constructor.arguments)
    >> (if List.exists (function Datatype.Rec | Datatype.Nested _ -> true | Datatype.Field _ -> false) constructor.arguments
        then disch_then (if assume then strip_assume_tac else fun _ -> all_tac) else all_tac) in
  (Datatype.induction_tactic layout.datatype >> repeat conj_tac) >>> List.map case layout.datatype.constructors

(* Close every goal by simplification and search. *)
let close ?(rules = []) ?(dests = []) ss =
  let rs = Rules.add_dests Rules.empty_rs dests in
  Tactics.(Reasoner.auto ~rs ~ss rules >> Reasoner.force ~rs ~ss rules)

(* An existing operation to adopt in place of a definition, with the facts
   its equations follow from. *)
type adoption = {
  operation : term;
  facts : thm list;
  refuse : 'a. string -> 'a;
  show : term -> string;
}

(* {1 Definitions} *)

let variable name ty = make_variable (name, ty)

let variables base types = List.mapi (fun index ty -> variable (indexed base (List.length types) index) ty) types

let pattern_variable value = Definition_spec.Variable (Syntax.destruct_variable value)

(* The fields of a constructor as pattern variables named [base1], …, with
   their shapes, at the live parameters [types]. *)
let field_variables layout types base (constructor, shapes) =
  let substitution = substitution layout types in
  List.mapi (fun index (argument, shape) ->
      let ty = match argument with
        | Datatype.Field ty -> substitute_types substitution ty
        | Datatype.Rec -> datatype_at layout types
        | Datatype.Nested _ as argument -> Datatype.argument_type (datatype_at layout types) argument in
      variable (base ^ string_of_int (index + 1)) ty, shape)
    (List.combine (constructor : Datatype.constructor).arguments shapes)

let constructor_at layout types (constructor : Datatype.constructor) =
  instantiate (substitution layout types) constructor.constant

let fresh_variable avoid name ty = variant avoid (variable name ty)

let mk_fst layout value = let (module T : Tuple.S) = layout.tuple in T.mk_fst value
let mk_snd layout value = let (module T : Tuple.S) = layout.tuple in T.mk_snd value
let mk_pair layout left right = let (module T : Tuple.S) = layout.tuple in T.mk_pair left right

(* The operation [name] of type [signature] by one equation for each
   constructor, applying [body] to the constructor and its fields: defined
   by structural recursion, or, given an adoption, the operation adopted,
   with each equation proved of it from the adoption's facts by case
   analysis of the arguments after the constructor's and simplification. *)
let define environment layout ~bound ~adoption ~name ~signature ~leading ~trailing body =
  let clause ~readable (constructor, shapes) =
    let fields = field_variables layout layout.live "x" (constructor, shapes) in
    { Definition_spec.quantified = [];
      arguments = List.map pattern_variable leading
                  @ [ Definition_spec.Constructor ((constructor : Datatype.constructor).constant,
                                                   List.map (fun (field, _) -> pattern_variable field) fields) ]
                  @ List.map pattern_variable trailing;
      body = body ~readable (constructor, shapes) fields } in
  let spec ~readable = { Definition_spec.name; signature; context = []; clauses = List.map (clause ~readable) layout.fields } in
  (* The equation of a clause, for the operation [constant] in place of the
     variable naming it in the clause. *)
  let statement constant (clause : Definition_spec.clause) =
    let self = to_variable (variable (Ident.to_string name) signature) in
    let variables = List.map (fun (name, ty) -> variable name ty)
        (List.concat_map Definition_spec.pattern_variables clause.arguments) in
    variables, Syntax.make_iterated_forall (variables, Syntax.make_equation (
        Syntax.make_applications (constant, List.map Definition_spec.pattern_term clause.arguments),
        substitute [ (constant, self) ] clause.body)) in
  match adoption with
  | None ->
      (* A call through a container the datatype is stored in is defined
         under the container's map; the equations are then restated as
         written, through its membership and universal predicate. *)
      let defined = Definition.define_function environment (spec ~readable:false) in
      let constant = make_constant_at_type (Environment.signature environment) (Ident.to_string name, signature) in
      let written = (spec ~readable:true).clauses in
      if List.for_all2 (fun (left : Definition_spec.clause) (right : Definition_spec.clause) ->
          Kernel.alpha_equal left.body right.body) (spec ~readable:false).clauses written
      then constant, defined.equations
      else
        let ss = simpset layout (Logic.conjuncts defined.equations) in
        let prove clause =
          let _, statement = statement constant clause in
          Tactics.prove ~bound statement Tactics.(repeat gen_tac >> close ~rules:(nested_rules layout) ss) in
        constant, Logic.list_conj (List.map prove written)
  | Some adoption ->
      let spec = spec ~readable:true in
      let constant = match Syntax.at_type adoption.operation signature with
        | constant -> constant
        | exception Refusal.Refused _ ->
            let syntax = Environment.syntax environment in
            adoption.refuse (Printf.sprintf "%s does not have a type of the form %s" (adoption.show adoption.operation)
                               (Printer.string_of_type (Printer.options syntax) signature)) in
      let ss = simpset layout adoption.facts in
      let prove (clause : Definition_spec.clause) =
        let variables, statement = statement constant clause in
        let open Tactics in
        let tactic = every (List.init (List.length variables - List.length trailing) (fun _ -> gen_tac))
                     >> every (List.map (fun _ -> cases layout ~assume:false) trailing)
                     >> close ~rules:(nested_rules layout) ss in
        try Tactics.prove ~bound statement tactic
        with Refusal.Refused _ ->
          adoption.refuse (Printf.sprintf "the facts given do not show that %s satisfies %s"
                             (adoption.show adoption.operation) (adoption.show statement)) in
      adoption.operation, Logic.list_conj (List.map prove spec.clauses)

let lift layer f =
  let domain, _ = Syntax.destruct_function_type (type_of layer.mapping) in
  let instance = instantiate (Syntax.type_match domain (type_of f) []) layer.mapping in
  make_application (instance, f)

(* When an outer map takes an inner map as an argument we need the inner
   laws as equalities of functions. In particular, mapping twice through
   two layers produces [outer (compose (inner f) (inner g))]. *)
let map_rewrites ~bound vocabulary layer =
  let identities = Logic.conjuncts layer.identities in
  let laws = layer.composition :: identities in
  let ss = Simp.addsimps Simp.basic_ss (laws @ Map_vocabulary.rules vocabulary) in
  let prove variables left right =
    let open Tactics in
    Logic.generalise_list variables
      (Tactics.prove ~bound (Syntax.make_equation (left, right))
         (fun_ext_tac >> gen_tac >> Simp.simp_tactic ss [])) in
  let identity law =
    let _, equation = Syntax.strip_forall (conclusion law) in
    let mapped, value = Syntax.destruct_application (Syntax.left_side equation) in
    prove [] mapped (identity_at vocabulary (type_of value)) in
  let composition = match fst (Syntax.strip_forall (conclusion layer.composition)) with
    | [ f; g; _ ] ->
        prove [ f; g ] (compose vocabulary (lift layer f) (lift layer g)) (lift layer (compose vocabulary f g))
    | _ -> Internal_error.violated "a unary map's composition law" in
  laws @ (composition :: List.map identity identities)

(* [T.map f₁ … fₖ (C x₁ … xₙ) = C (m x₁) … (m xₙ)], where [m] applies the
   function of a live parameter, lifts it through any enclosing maps,
   composes it after a function field, maps the components of a pair and
   recurses into the datatype. *)
let define_map environment layout ~bound ~adoption ~vocabulary ~name targets =
  let functions = variables "f" (List.map2 (fun a b -> function_type (a, b)) layout.live targets) in
  let signature = arrows (List.map type_of functions) (function_type (datatype_at layout layout.live,
                                                                       datatype_at layout targets)) in
  let self = Syntax.make_applications (variable (Ident.to_string name) signature, functions) in
  let lifted index maps = List.fold_right lift maps (Internal_error.nth functions index) in
  let rec mapped avoid shape value = match shape with
    | Fixed -> value
    | Element (index, maps) -> make_application (lifted index maps, value)
    | Recursive -> make_application (self, value)
    | Nested nesting ->
        nested_apply (nested_map nesting (datatype_at layout layout.live) (datatype_at layout targets)) [ self; value ]
    | Contained (index, nesting) ->
        nested_apply (nested_map nesting (Internal_error.nth layout.live index) (Internal_error.nth targets index))
          [ Internal_error.nth functions index; value ]
    | Function (_, Element (index, maps)) -> compose vocabulary (lifted index maps) value
    | Function (domain, codomain) ->
        let s = fresh_variable (value :: avoid) "s" domain in
        Syntax.make_abstractions ([ s ], mapped (s :: avoid) codomain (make_application (value, s)))
    | Pair (left, right) ->
        mk_pair layout (mapped avoid left (mk_fst layout value)) (mapped avoid right (mk_snd layout value)) in
  define environment layout ~bound ~adoption ~name ~signature ~leading:functions ~trailing:[] (fun ~readable:_ (constructor, _) fields ->
      let avoid = functions @ List.map fst fields in
      Syntax.make_applications (constructor_at layout targets constructor,
                                List.map (fun (field, shape) -> mapped avoid shape field) fields))

(* The contribution of a field to [T.member y], [None] where it holds no
   element of the parameter. A container the datatype is stored in
   contributes [∃t. member t ts ∧ T.member y t] as written, and is defined
   as the membership of truth among the images of its map,
   [member ⊤ (map (T.member y) ts)]. *)
let rec contains layout ~readable ~self ~index avoid element shape value = match shape with
  | Fixed -> None
  | Element (other, _) -> if other = index then Some (Syntax.make_equation (element, value)) else None
  | Contained (other, nesting) ->
      if other = index then Some (nested_apply (nested_member nesting (type_of element)) [ element; value ]) else None
  | Recursive -> Some (Syntax.make_applications (self, [ element; value ]))
  | Nested nesting ->
      let ty = layout.datatype.ty in
      if readable then
        let t = fresh_variable (element :: value :: avoid) "t" ty in
        Some (Syntax.make_exists (t, Syntax.make_conjunction (
            nested_apply (nested_member nesting ty) [ t; value ],
            Syntax.make_applications (self, [ element; t ]))))
      else
        Some (nested_apply (nested_member nesting prop_type) [
            Syntax.truth_term;
            nested_apply (nested_map nesting ty prop_type) [ make_application (self, element); value ] ])
  | Function (domain, codomain) ->
      let s = fresh_variable (element :: value :: avoid) "s" domain in
      Option.map (fun body -> Syntax.make_exists (s, body))
        (contains layout ~readable ~self ~index (s :: avoid) element codomain (make_application (value, s)))
  | Pair (left, right) ->
      (match contains layout ~readable ~self ~index avoid element left (mk_fst layout value),
             contains layout ~readable ~self ~index avoid element right (mk_snd layout value) with
       | Some left, Some right -> Some (Syntax.make_disjunction (left, right))
       | (Some _ as one), None | None, (Some _ as one) -> one
       | None, None -> None)

let define_member environment layout ~bound ~adoption ~name index =
  let element = variable "y" (Internal_error.nth layout.live index) in
  let signature = arrows [ type_of element; layout.datatype.ty ] prop_type in
  let self = variable (Ident.to_string name) signature in
  define environment layout ~bound ~adoption ~name ~signature ~leading:[ element ] ~trailing:[] (fun ~readable _ fields ->
      let avoid = element :: List.map fst fields in
      match List.filter_map (fun (field, shape) -> contains layout ~readable ~self ~index avoid element shape field)
              fields with
      | [] -> Syntax.falsity_term
      | contributions -> Syntax.make_disjunctions contributions)

(* The contribution of a field to [T.every P], [None] where it holds no
   element of the parameter. A container the datatype is stored in
   contributes [every (T.every P) ts] as written, and is defined as the
   universal predicate of its map's images, [every (λb. b) (map (T.every P)
   ts)]. *)
let rec holds layout ~readable ~self ~index avoid predicate shape value = match shape with
  | Fixed -> None
  | Element (other, _) -> if other = index then Some (make_application (predicate, value)) else None
  | Contained (other, nesting) ->
      if other = index then
        Some (nested_apply (nested_every nesting (fst (Syntax.destruct_function_type (type_of predicate)))) [ predicate; value ])
      else None
  | Recursive -> Some (Syntax.make_applications (self, [ predicate; value ]))
  | Nested nesting ->
      let ty = layout.datatype.ty in
      let recursive = make_application (self, predicate) in
      if readable then Some (nested_apply (nested_every nesting ty) [ recursive; value ])
      else
        let b = fresh_variable (predicate :: value :: avoid) "b" prop_type in
        Some (nested_apply (nested_every nesting prop_type) [
            make_abstraction (b, b); nested_apply (nested_map nesting ty prop_type) [ recursive; value ] ])
  | Function (domain, codomain) ->
      let s = fresh_variable (predicate :: value :: avoid) "s" domain in
      Option.map (fun body -> Syntax.make_forall (s, body))
        (holds layout ~readable ~self ~index (s :: avoid) predicate codomain (make_application (value, s)))
  | Pair (left, right) ->
      (match holds layout ~readable ~self ~index avoid predicate left (mk_fst layout value),
             holds layout ~readable ~self ~index avoid predicate right (mk_snd layout value) with
       | Some left, Some right -> Some (Syntax.make_conjunction (left, right))
       | (Some _ as one), None | None, (Some _ as one) -> one
       | None, None -> None)

let define_every environment layout ~bound ~adoption ~name index =
  let predicate = variable "P" (function_type (Internal_error.nth layout.live index, prop_type)) in
  let signature = arrows [ type_of predicate; layout.datatype.ty ] prop_type in
  let self = variable (Ident.to_string name) signature in
  define environment layout ~bound ~adoption ~name ~signature ~leading:[ predicate ] ~trailing:[] (fun ~readable _ fields ->
      let avoid = predicate :: List.map fst fields in
      Syntax.make_conjunctions
        (List.filter_map (fun (field, shape) -> holds layout ~readable ~self ~index avoid predicate shape field) fields))

(* [T.related R₁ … Rₖ (C xs) t = (case t of C ys ⇒ ⋀ related fields | _ ⇒ ⊥)]. *)
let define_related environment layout ~bound ~adoption ~name targets =
  let relations = variables "R" (List.map2 (fun a b -> relation_type (a, b)) layout.live targets) in
  let target_type = datatype_at layout targets in
  let signature = arrows (List.map type_of relations) (relation_type (layout.datatype.ty, target_type)) in
  let self = Syntax.make_applications (variable (Ident.to_string name) signature, relations) in
  let other = variable "t" target_type in
  let eliminator = layout.datatype.eliminator in
  let branch_type entry =
    arrows (List.map (fun (field, _) -> type_of field) (field_variables layout targets "z" entry)) prop_type in
  let case = Syntax.at_type eliminator.combinator
      (arrows (List.map branch_type layout.fields) (function_type (target_type, prop_type))) in
  (* A container the datatype is stored in relates its contents by the
     lift, [related (T.related R) ts us] as written; it is defined through
     the container's map with complete calls, [related (λg b. g b) (map
     (λt u. T.related R t u) ts) us]. *)
  let rec relates ~readable avoid shape left right = match shape with
    | Fixed -> Syntax.make_equation (left, right)
    | Element (index, _) -> Syntax.make_applications (Internal_error.nth relations index, [ left; right ])
    | Contained (index, nesting) ->
        nested_apply (nested_related nesting (Internal_error.nth layout.live index) (Internal_error.nth targets index))
          [ Internal_error.nth relations index; left; right ]
    | Recursive -> Syntax.make_applications (self, [ left; right ])
    | Nested nesting ->
        let source = layout.datatype.ty in
        if readable then nested_apply (nested_related nesting source target_type) [ self; left; right ]
        else
          let test = function_type (target_type, prop_type) in
          let t = fresh_variable (left :: right :: avoid) "t" source in
          let u = fresh_variable (t :: left :: right :: avoid) "u" target_type in
          let g = fresh_variable (left :: right :: avoid) "g" test in
          let b = fresh_variable (g :: left :: right :: avoid) "b" target_type in
          let tests = nested_apply (nested_map nesting source test) [
              Syntax.make_abstractions ([ t; u ], Syntax.make_applications (self, [ t; u ])); left ] in
          nested_apply (nested_related nesting test target_type) [
              Syntax.make_abstractions ([ g; b ], make_application (g, b)); tests; right ]
    | Function (domain, codomain) ->
        let s = fresh_variable (left :: right :: avoid) "s" domain in
        Syntax.make_forall (s, relates ~readable (s :: avoid) codomain (make_application (left, s))
                                 (make_application (right, s)))
    | Pair (first, second) ->
        Syntax.make_conjunction (relates ~readable avoid first (mk_fst layout left) (mk_fst layout right),
                                 relates ~readable avoid second (mk_snd layout left) (mk_snd layout right)) in
  define environment layout ~bound ~adoption ~name ~signature ~leading:relations ~trailing:[ other ]
    (fun ~readable (constructor, shapes) fields ->
      let matching = field_variables layout targets "y" (constructor, shapes) in
      let avoid = other :: relations @ List.map fst fields @ List.map fst matching in
      let branch ((candidate : Datatype.constructor), shapes) =
        if Kernel.alpha_equal candidate.constant (constructor : Datatype.constructor).constant then
          Syntax.make_abstractions (List.map fst matching,
                                    Syntax.make_conjunctions
                                      (List.map2 (fun (left, shape) (right, _) -> relates ~readable avoid shape left right)
                                         fields matching))
        else Syntax.make_abstractions (List.map fst (field_variables layout targets "z" (candidate, shapes)),
                                       Syntax.falsity_term) in
      Syntax.make_applications (case, List.map branch layout.fields @ [ other ]))

(* {1 Laws} *)

type law = {
  name : string;
  fixed : term list;  (** Free in the proof; quantified first in the statement. *)
  induct : term;  (** The variable of the induction. *)
  split : term list;  (** Variables of the datatype taken apart by cases in each case of the induction. *)
  others : term list;
  body : term;
  extensional : bool;  (** Whether the proof compares functions and pairs by their values and components. *)
}

(* [⊢ ∀f g. (f = g) = (∀x. f x = g x)] and [⊢ ∀p q. (p = q) = (fst p = fst q
   ∧ snd p = snd q)], for laws that state an equality of values whose fields
   are functions or pairs. *)
let extensionality layout =
  let (module T : Tuple.S) = layout.tuple in
  let a = make_type_variable "α" and b = make_type_variable "β" in
  let f = variable "f" (function_type (a, b)) and g = variable "g" (function_type (a, b)) and x = variable "x" a in
  let functions = Tactics.prove ~bound:World.intuitionistic
      (Syntax.make_iterated_forall ([ f; g ], Syntax.make_equation (
           Syntax.make_equation (f, g),
           Syntax.make_forall (x, Syntax.make_equation (make_application (f, x), make_application (g, x))))))
      (Reasoner.auto []) in
  let p = variable "p" (T.product_type a b) and q = variable "q" (T.product_type a b) in
  let ss = Simp.addsimps Simp.basic_ss (T.Product.pair_inj_eq :: T.rewrites) in
  let open Tactics in
  let pairs = Tactics.prove ~bound:World.intuitionistic
      (Syntax.make_iterated_forall ([ p; q ], Syntax.make_equation (
           Syntax.make_equation (p, q),
           Syntax.make_conjunction (Syntax.make_equation (T.mk_fst p, T.mk_fst q),
                                    Syntax.make_equation (T.mk_snd p, T.mk_snd q)))))
      (induction_tac T.Product.induction >> gen_tac >> gen_tac >> induction_tac T.Product.induction
       >> gen_tac >> gen_tac >> Simp.simp_tactic ss []) in
  [ functions; pairs ]

(* Prove a law by induction on its variable, taking the [split] variables
   apart by cases, and closing each case by simplification and search with
   the operations' equations, the vocabulary's rules and the datatype's
   theorems. A case simplification closes alone is closed by it before any
   search: search takes an equation of propositions apart first, and
   through a composite container, as [list (list (T α))], the halves are
   far harder for it than the whole is for the simplifier. A case is also
   closed before the next variable is split: the cases of a law over
   [s], [t] and [u] in which [s] and [t] have different constructors are
   closed by their relation's falsity at once, so the splits cost the square
   of the number of constructors, not the cube. *)
let prove_law layout ~bound ~refuse ~rules law =
  let ss = simpset layout (rules @ if law.extensional then extensionality layout else []) in
  let open Tactics in
  let closing = Simp.assumptions_full_simp_tactic ss [] >> no_tac in
  let finish = closing <|> close ~rules:(nested_rules layout) ~dests:(nested_dests layout) ss in
  let rec splits = function
    | [] -> finish
    | [ _ ] -> cases layout ~assume:false >> finish
    | _ :: rest -> cases layout ~assume:false >> (closing <|> splits rest) in
  let tactic = cases layout ~assume:true >> splits law.split in
  let quantified = law.induct :: law.split @ law.others in
  let statement = Syntax.make_iterated_forall (quantified, law.body) in
  let proved = try Tactics.prove ~bound statement tactic
    with Refusal.Refused {reason = message; _} -> refuse ("the law " ^ law.name ^ " could not be proved: " ^ message) in
  Logic.generalise_list (law.fixed @ quantified) (Logic.specialise_list quantified proved)

(* The laws simplification uses, as the table of the interface states. *)
let simplification_laws = [ "map_identity"; "member_map"; "related_equal" ]

(* [⊢ ∀fs gs s t. s = t ⇒ A1 ⇒ ... ⇒ An ⇒ map fs s = map gs t], the congruence
   rule the simplifier descends through a map by, from the law [⊢ ∀fs gs t.
   A1 ⇒ ... ⇒ An ⇒ map fs t = map gs t] whose premises [Ai] say that the
   functions agree on the members of [t]: the value is simplified first, to
   [t], and each function then at a member of it, which the simplifier
   assumes while it does so. *)
let congruence_rule law =
  let variables, body = Syntax.strip_forall (conclusion law) in
  let functions, value = match List.rev variables with
    | value :: functions -> List.rev functions, value
    | [] -> Internal_error.violated "a congruence law over no value" in
  let premises, _ = Syntax.strip_implications body in
  let other = variant variables (make_variable ("s", type_of value)) in
  let same = Syntax.make_equation (other, value) in
  let agreed = List.fold_left (fun th premise -> Logic.modus_ponens th (Conversion.assumption premise))
      (Logic.specialise_list variables law) premises in
  (* A congruence law is about an application. *)
  let[@warning "-4"] left = match Syntax.left_side (conclusion agreed) with
    | Application (prefix, _, _) -> application_congruence (Conversion.reflexive prefix) (Conversion.assumption same)
    | _ -> Internal_error.violated "a congruence law not about an application" in
  Logic.generalise_list (functions @ [ other; value ])
    (Logic.discharge same (List.fold_right Logic.discharge premises (transitivity left agreed)))

(* {1 Derivation} *)

(* A container interface's specification, with the optional operations the
   request adopts. *)
let spec ~datatype ~mapping ~lifting ~member ~every ~invariance operations =
  let optional kind = List.assoc_opt kind operations in
  { Container_interface_spec.datatype; mapping; lifting; member; every; invariance;
    equal_by = optional Container_interface_registry.Equal_by; compare_by = optional Compare_by; total = optional Total }

type kind = Map | Member | Every | Related

(* What is to be derived, with the vocabulary it is stated in. *)
type request =
  | DefineMap of Map_vocabulary.t
  | DefineMember
  | DefineEvery
  | DefineRelated of Related_vocabulary.t

let kind_of = function
  | DefineMap _ -> Map
  | DefineMember -> Member
  | DefineEvery -> Every
  | DefineRelated _ -> Related

(* The facts a request cites about the optional container operations it
   adopts, recorded with them. *)
let optional_laws (context : Derivation_handler.context) =
  List.filter (fun fact ->
      List.exists (fun (_, operation) -> Syntax.is_constant operation && Container_interface_registry.mentions operation fact)
        context.container_operations) context.facts

(* The heads of the types with a registered container interface. *)
let registered_heads environment =
  List.map (fun (entry : Container_interface_registry.entry) -> fst (Syntax.destruct_type entry.value_type))
    (Container_interface_registry.entries (Environment.container_interfaces environment))

(* Whether [ty] is built from [parameter] by function spaces with fixed
   domains, products and types with registered container interfaces, so
   that its container in [parameter] is assembled from public operations
   rather than certified afresh. *)
let rec assembled registered tuple parameter ty =
  not (occurs parameter ty) || type_equal ty parameter
  || (match function_parts ty with
      | Some (domain, codomain) -> not (occurs parameter domain) && assembled registered tuple parameter codomain
      | None ->
          (match product_factors tuple ty with
           | Some (left, right) -> assembled registered tuple parameter left && assembled registered tuple parameter right
           | None ->
               let name, arguments = Syntax.destruct_type ty in
               List.mem name registered && List.for_all (assembled registered tuple parameter) arguments))

(* The certified container of a field's type in one of the datatype's
   parameters, the first in declared order that has one usable for the
   derived operations, resolved once for each type. The container's map
   must apply its function to whole stored values, as [map f] for [list α]
   does, and not to parts of them, as [map (λp. (fst p, f (snd p)))] for
   [list (ν × α)] does; a resolution that fails leaves nothing declared. *)
let containing (context : Derivation_handler.context) =
  match context.containers with
  | None -> fun _ -> None
  | Some resolve ->
      let environment = context.environment in
      let parameters = snd (Syntax.destruct_type context.datatype.ty) in
      let registered = lazy (registered_heads environment) in
      let resolved = ref [] and count = ref 0 in
      let attempt ty parameter =
        if not (assembled (Lazy.force registered) context.tuple parameter ty) then None
        else begin
          incr count;
          let name = Generated_name.internal (Printf.sprintf "%s_field_%d" (Ident.basename context.derivation) !count)
              context.name in
          let usable (nesting : Datatype_registry.nesting) = reduces nesting || not (applies_to_parts nesting) in
          match Environment.transaction environment (fun () ->
              let nesting = resolve ~name ~hole:parameter ty in
              if usable nesting then nesting else Refusal.refuse "a map applying its function to parts") with
          | nesting -> Some (parameter, nesting)
          | exception Refusal.Refused {origin = Not_applicable; _} -> None
        end in
      fun ty ->
        match List.find_opt (fun (other, _) -> type_equal other ty) !resolved with
        | Some (_, found) -> found
        | None ->
            let found = List.find_map (attempt ty) (List.filter (fun parameter -> occurs parameter ty) parameters) in
            resolved := (ty, found) :: !resolved;
            found

let derive request (context : Derivation_handler.context) : Derivation_handler.product =
  let kind = kind_of request in
  let environment = context.environment in
  let syntax = Environment.syntax environment in
  let show_type ty = Printer.string_of_type_in (Printer.options syntax) context.scope ty in
  let refuse message =
    Refusal.refuse (Printf.sprintf "deriving %s for %s: %s" (Ident.basename context.derivation)
                (show_type context.datatype.ty) message) in
  let earlier = earlier environment context.name in
  let layered =
    if kind = Map || Option.is_some earlier.map then layers (Environment.derivations environment)
    else fun _ -> None in
  let contained = containing context in
  let through ty = match contained ty with
    | Some (parameter, nesting) -> Some (parameter, Contained_in nesting)
    | None -> Option.map (fun (parameter, maps) -> parameter, Layered maps) (layered ty) in
  let layout = layout through context.tuple context.datatype in
  if layout.maps <> [] && (kind <> Map || Option.is_some earlier.member || Option.is_some earlier.every
                           || Option.is_some earlier.related) then
    refuse "only map can be derived through the maps of ordinary fields";
  List.iter (fun (nesting : Datatype_registry.nesting) ->
      if not (reduces nesting) && applies_to_parts nesting then
        refuse (Printf.sprintf "the datatype is stored in %s, whose map applies its function to a part of each stored value, where the laws of a derived operation cannot yet be proved; define the operation with fun"
                  (show_type (substitute_types [ context.datatype.ty, to_type_variable nesting.hole ] nesting.body))))
    (stored layout);
  if layout.live = [] then
    refuse ("no parameter occurs only as a field, in the codomain of a function or in a product"
            ^ if kind = Map then ", possibly under previously derived maps" else "");
  let count = count layout in
  let avoid = type_variables context.datatype.ty in
  let named role = Generated_name.member role context.name in
  let simps name equations = Generated_name.member "simps" name, Logic.conjuncts equations, [ Attribute.Simp ] in
  (* The operation this derivation defines, the operations made so far with
     it among them, its constants by role and the facts to publish. *)
  let adoption = Option.map (fun operation ->
      let show term = Printer.string_of_term_in (Printer.options syntax) context.scope term in
      { operation; facts = context.facts; refuse = (fun message -> refuse message); show })
      context.adopted in
  (* An adopted operation keeps its own equations; a defined one publishes
     those it is defined by. *)
  let simps name equations = if Option.is_some adoption then [] else [ simps name equations ] in
  let operations, defined, equations, published =
    match request with
    | DefineMap vocabulary ->
        let name = named "map" in
        let map, equations = define_map environment layout ~bound:context.bound ~adoption ~vocabulary ~name (fresh_types ~avoid count) in
        { earlier with map = Some (map, equations, vocabulary) }, [ "map", map ], equations, simps name equations
    | DefineRelated vocabulary ->
        let exact describe (nesting : Datatype_registry.nesting) =
          match nesting.relation with
          | Ok _ -> ()
          | Error reason ->
              refuse (Printf.sprintf "%s %s, which has no relation lift proved exact: %s" describe
                        (show_type nesting.body) reason) in
        List.iter (exact "the datatype is stored in") (stored layout);
        List.iter (exact "a field is of type") (holding layout);
        let name = named "related" in
        let related, equations = define_related environment layout ~bound:context.bound ~adoption ~name (fresh_types ~avoid count) in
        { earlier with related = Some (related, equations, vocabulary) }, [ "related", related ], equations,
        simps name equations
    | DefineMember | DefineEvery ->
        (* The enclosing arm leaves only Member and Every. *)
        let base, define = match kind with Member -> "member", define_member | Every | Map | Related -> "every", define_every in
        if count > 1 && Option.is_some adoption then
          refuse (Printf.sprintf "there are %d live parameters, and an adopted %s would serve only one" count base);
        let made = List.init count (fun index ->
            let name = named (indexed base count index) in
            name, define environment layout ~bound:context.bound ~adoption ~name index) in
        let constants = List.map (fun (_, (constant, _)) -> constant) made in
        let equations = Logic.list_conj (List.map (fun (_, (_, equations)) -> equations) made) in
        (* The enclosing arm leaves only Member and Every. *)
        (match kind with
         | Member -> { earlier with member = Some (constants, equations) }
         | Every | Map | Related -> { earlier with every = Some (constants, equations) }),
        List.map (fun (name, (constant, _)) -> Ident.basename name, constant) made, equations,
        List.concat_map (fun (name, (_, equations)) -> simps name equations) made in
  let rules =
    List.concat_map Logic.conjuncts
      (List.filter_map Fun.id [
          Option.map (fun (_, equations, _) -> equations) operations.map;
          Option.map snd operations.member;
          Option.map snd operations.every;
          Option.map (fun (_, equations, _) -> equations) operations.related ])
    @ Option.fold ~none:[] ~some:(fun (_, _, vocabulary) ->
        Map_vocabulary.rules vocabulary @ List.concat_map (map_rewrites ~bound:context.bound vocabulary) layout.maps) operations.map
    @ Option.fold ~none:[] ~some:(fun (_, _, vocabulary) -> Related_vocabulary.rules vocabulary) operations.related in
  let source = layout.live in
  let middle = fresh_types ~avoid count in
  let final = fresh_types ~avoid:(avoid @ middle) count in
  let value name types = variable name (datatype_at layout types) in
  let functions base sources targets = variables base (List.map2 (fun a b -> function_type (a, b)) sources targets) in
  let relations base sources targets = variables base (List.map2 (fun a b -> relation_type (a, b)) sources targets) in
  let indices = List.init count Fun.id in
  let applied operation arguments = Syntax.make_applications (operation, arguments) in
  let mapped map functions argument =
    let sources = List.map (fun f -> fst (Syntax.destruct_function_type (type_of f))) functions in
    let targets = List.map (fun f -> snd (Syntax.destruct_function_type (type_of f))) functions in
    applied (map_at map layout sources targets) (functions @ [ argument ]) in
  let relate related relations left right =
    let parts relation =
      let source, rest = Syntax.destruct_function_type (type_of relation) in
      source, fst (Syntax.destruct_function_type rest) in
    let sources, targets = List.split (List.map parts relations) in
    applied (related_at related layout sources targets) (relations @ [ left; right ]) in
  let member members index types element container =
    applied (member_at (Internal_error.nth members index) layout index types) [ element; container ] in
  let premises premise body = List.fold_right (fun index body -> Syntax.make_implication (premise index, body)) indices body in
  let pointwise r q index =
    let r = Internal_error.nth r index and q = Internal_error.nth q index in
    let source, rest = Syntax.destruct_function_type (type_of r) in
    let x = variable "x" source and y = variable "y" (fst (Syntax.destruct_function_type rest)) in
    Syntax.make_iterated_forall ([ x; y ], Syntax.make_implication (applied r [ x; y ], applied q [ x; y ])) in
  let involves kinds = List.mem kind kinds in
  (* Each group of laws shares a name, one law for each live parameter where
     the law concerns one. *)
  let groups = List.concat [
      (match operations.map with
       | Some (map, _, vocabulary) when involves [ Map ] ->
           let t = value "t" source in
           let f = functions "f" middle final and g = functions "g" source middle in
           (* The identity law is also stated of the identity written as an
              abstraction, the form in which the map congruence leaves a
              map of functions each simplifying to its argument. *)
           let abstraction ty = let x = variable "x" ty in make_abstraction (x, x) in
           let identity identities =
             { name = "map_identity"; fixed = []; induct = t; split = []; others = []; extensional = false;
               body = Syntax.make_equation (mapped map identities t, t) } in
           [ [ identity (List.map (identity_at vocabulary) source); identity (List.map abstraction source) ];
             [ { name = "map_compose"; fixed = f @ g; induct = t; split = []; others = []; extensional = false;
                 body = Syntax.make_equation (mapped map f (mapped map g t),
                                              mapped map (List.map2 (compose vocabulary) f g) t) } ] ]
       | _ -> []);
      (match operations.map, operations.member with
       | Some (map, _, _), Some (members, _) when involves [ Map; Member ] ->
           let t = value "t" source in
           let f = functions "f" source middle and g = functions "g" source middle in
           let member_map index =
             let y = variable "y" (Internal_error.nth middle index) and x = variable "x" (Internal_error.nth source index) in
             { name = "member_map"; fixed = f; induct = t; split = []; others = [ y ]; extensional = false;
               body = Syntax.make_equation (
                   member members index middle y (mapped map f t),
                   Syntax.make_exists (x, Syntax.make_conjunction (
                       member members index source x t,
                       Syntax.make_equation (y, make_application (Internal_error.nth f index, x))))) } in
           let agree index =
             let x = variable "x" (Internal_error.nth source index) in
             Syntax.make_forall (x, Syntax.make_implication (
                 member members index source x t,
                 Syntax.make_equation (make_application (Internal_error.nth f index, x),
                                       make_application (Internal_error.nth g index, x)))) in
           [ List.map member_map indices;
             [ { name = "map_congruence"; fixed = f @ g; induct = t; split = []; others = []; extensional = false;
                 body = premises agree (Syntax.make_equation (mapped map f t, mapped map g t)) } ] ]
       | _ -> []);
      (match operations.every, operations.member with
       | Some (everies, _), Some (members, _) when involves [ Every; Member ] ->
           let t = value "t" source in
           let every_member index =
             let predicate = variable "P" (function_type (Internal_error.nth source index, prop_type)) in
             let x = variable "x" (Internal_error.nth source index) in
             { name = "every_member"; fixed = [ predicate ]; induct = t; split = []; others = []; extensional = false;
               body = Syntax.make_equation (
                   applied (every_at (Internal_error.nth everies index) layout index source) [ predicate; t ],
                   Syntax.make_forall (x, Syntax.make_implication (member members index source x t,
                                                                   make_application (predicate, x)))) } in
           [ List.map every_member indices ]
       | _ -> []);
      (match operations.related with
       | Some (related, _, vocabulary) when involves [ Related ] ->
           let s = value "s" source and t = value "t" middle and t' = value "t" source and u = value "u" final in
           let r = relations "R" source middle and q = relations "S" source middle in
           let after = relations "S" middle final in
           [ [ { name = "related_equal"; fixed = []; induct = s; split = [ t' ]; others = []; extensional = true;
                 body = Syntax.make_equation (relate related (List.map (relation_identity_at vocabulary) source) s t',
                                              Syntax.make_equation (s, t')) } ];
             [ { name = "related_mono"; fixed = r @ q; induct = s; split = [ t ]; others = []; extensional = false;
                 body = premises (pointwise r q)
                     (Syntax.make_implication (relate related r s t, relate related q s t)) } ];
             [ { name = "related_converse"; fixed = r; induct = s; split = [ t ]; others = []; extensional = false;
                 body = Syntax.make_equation (relate related (List.map (converse vocabulary) r) t s,
                                              relate related r s t) } ];
             [ { name = "related_compose"; fixed = r @ after; induct = s; split = [ t; u ]; others = []; extensional = false;
                 body = Syntax.make_implication (relate related r s t, Syntax.make_implication (
                     relate related after t u,
                     relate related (List.map2 (relation_compose vocabulary) r after) s u)) } ] ]
       | _ -> []);
      (match operations.map, operations.related with
       | Some (map, _, vocabulary), Some (related, _, _) when involves [ Map; Related ] ->
           let s = value "s" source in
           let f = functions "f" source middle and r = relations "R" middle final and t = value "t" final in
           let g = functions "g" middle final and q = relations "R" source final and t' = value "t" middle in
           let after relation g =
             let x = variable "x" (fst (Syntax.destruct_function_type (type_of relation))) in
             let y = variable "y" (fst (Syntax.destruct_function_type (type_of g))) in
             Syntax.make_abstractions ([ x; y ], applied relation [ x; make_application (g, y) ]) in
           [ [ { name = "related_map_left"; fixed = r @ f; induct = s; split = [ t ]; others = []; extensional = false;
                 body = Syntax.make_equation (relate related r (mapped map f s) t,
                                              relate related (List.map2 (compose vocabulary) r f) s t) } ];
             [ { name = "related_map_right"; fixed = q @ g; induct = s; split = [ t' ]; others = []; extensional = false;
                 body = Syntax.make_equation (relate related q s (mapped map g t'),
                                              relate related (List.map2 after q g) s t') } ] ]
       | _ -> []);
      (match operations.member, operations.related with
       | Some (members, _), Some (related, _, _) when involves [ Member; Related ] ->
           let t = value "t" source in
           let reflexive = relations "R" source source in
           let reflexive_at index =
             let x = variable "x" (Internal_error.nth source index) in
             Syntax.make_forall (x, Syntax.make_implication (member members index source x t,
                                                             applied (Internal_error.nth reflexive index) [ x; x ])) in
           let s = value "s" source and t' = value "t" middle in
           let r = relations "R" source middle in
           let related_member index =
             let x = variable "x" (Internal_error.nth source index) and y = variable "y" (Internal_error.nth middle index) in
             { name = "related_member"; fixed = r; induct = s; split = [ t' ]; others = [ x ]; extensional = false;
               body = Syntax.make_implication (relate related r s t', Syntax.make_implication (
                   member members index source x s,
                   Syntax.make_exists (y, Syntax.make_conjunction (member members index middle y t',
                                                                   applied (Internal_error.nth r index) [ x; y ])))) } in
           [ [ { name = "related_refl"; fixed = reflexive; induct = t; split = []; others = []; extensional = false;
                 body = premises reflexive_at (relate related reflexive t t) } ];
             List.map related_member indices ]
       | _ -> []);
    ] in
  let laws = List.map (fun group ->
      let name = (Internal_error.head group).name in
      let theorems = List.map (prove_law layout ~bound:context.bound ~refuse ~rules) group in
      (* The congruence law is published in the form of a congruence rule,
         which a proof names with [cong:] where the simplifier is to rewrite
         the functions a map applies under the assumption that their
         arguments are members.  It is not registered as one: rewriting
         every map in sight to a comprehension would leave a law stated of
         the map unmatched. *)
      if String.equal name "map_congruence" then
        Generated_name.member name context.name, List.map congruence_rule theorems, []
      else
        Generated_name.member name context.name, theorems,
        if List.mem name simplification_laws then [ Attribute.Simp ] else []) groups in
  (* Once all four operations exist, they are registered as the datatype's
     container interface at its live parameter, recertified from their
     equations and the rules of their vocabularies. The structural
     certificate covers a datatype stored in other datatypes, products,
     function spaces and their composites, such as a list of lists of its
     values or a function from the naturals to its values. *)
  (match context.register_container, operations.map, operations.related, operations.member, operations.every with
   | Some register, Some (map, map_equations, map_vocabulary), Some (related, related_equations, related_vocabulary),
     Some ([ member ], member_equations), Some ([ every ], every_equations) when count = 1 ->
       let cases = context.datatype.eliminator.equations in
       register ~name:(Generated_name.internal "container" context.name)
         (spec ~datatype:context.name ~mapping:map ~lifting:related ~member ~every ~invariance:None
            context.container_operations)
         ~facts:(List.concat_map Logic.conjuncts [ map_equations; related_equations; member_equations; every_equations ]
                 @ cases @ Map_vocabulary.rules map_vocabulary @ Related_vocabulary.rules related_vocabulary @ optional_laws context)
   | _ -> ());
  let map_laws = List.filter_map (fun (name, theorems, _) ->
      match Ident.basename name with
      | ("map_identity" | "map_compose") as role -> Some (role, Logic.list_conj theorems)
      | _ -> None) laws in
  { instances = []; operations = defined; laws = ("simps", equations) :: map_laws; facts = published @ laws }

let accept_none name ~terms ~facts:_ =
  if terms <> [] then Refusal.refuse (name ^ ": the derivation binds no roles")

let no_bindings () : Derivation_registry.bindings = { Derivation_registry.terms = []; facts = [] }

let shape_failure name environment scope role expected actual =
  let syntax = Environment.syntax environment in
  let show ty = Printer.string_of_type_in (Printer.options syntax) scope ty in
  Refusal.refuse (Printf.sprintf "%s: %s must have a type of the form %s, not %s" name role (show expected) (show actual))

(* The term bound to [role], at the instance [expected] of its type. *)
let typed name environment scope terms role expected =
  let value = match List.assoc_opt role terms with
    | Some value -> value
    | None -> Refusal.refuse (name ^ ": no term is bound to " ^ role) in
  match Syntax.at_type value expected with
  | instance -> value, instance
  | exception Refusal.Refused _ -> shape_failure name environment scope role expected (type_of value)

let rule name environment scope facts ~left ~right =
  match Derivation_handler.rule facts ~left ~right with
  | Some rule -> Logic.generalise_all rule
  | None ->
      let syntax = Environment.syntax environment in
      let show term = Printer.string_of_term_in (Printer.options syntax) scope term in
      Refusal.refuse (Printf.sprintf "%s: no fact given rewrites %s to %s" name (show left) (show right))

module Map = struct
  type vocabulary = Map_vocabulary.t

  let name = map_handler
  let encode = Map_vocabulary.encode
  let decode = Map_vocabulary.decode

  let roles : Derivation_handler.role list = [
    { role = "identity"; description = "the identity function" };
    { role = "compose"; description = "the composition of two functions" };
  ]

  let accept environment ~scope ~type_class:_ ~terms ~facts =
    let a = make_type_variable "α" and b = make_type_variable "β" and c = make_type_variable "γ" in
    let identity, identity_at = typed name environment scope terms "identity" (function_type (a, a)) in
    let compose, compose_at = typed name environment scope terms "compose"
        (arrows [ function_type (b, c); function_type (a, b) ] (function_type (a, c))) in
    let x = variable "x" a and f = variable "f" (function_type (a, b)) and g = variable "g" (function_type (b, c)) in
    let identity_rule = rule name environment scope facts ~left:(make_application (identity_at, x)) ~right:x in
    let compose_rule = rule name environment scope facts ~left:(Syntax.make_applications (compose_at, [ g; f; x ]))
        ~right:(make_application (g, make_application (f, x))) in
    { Map_vocabulary.identity; compose; identity_rule; compose_rule }

  let derive vocabulary = derive (DefineMap vocabulary)
end

module Member = struct
  type vocabulary = unit

  let name = member_handler
  let encode () = no_bindings ()
  let decode _ = ()
  let roles : Derivation_handler.role list = []
  let accept _ ~scope:_ ~type_class:_ ~terms ~facts = accept_none name ~terms ~facts
  let derive () = derive DefineMember
end

module Every = struct
  type vocabulary = unit

  let name = every_handler
  let encode () = no_bindings ()
  let decode _ = ()
  let roles : Derivation_handler.role list = []
  let accept _ ~scope:_ ~type_class:_ ~terms ~facts = accept_none name ~terms ~facts
  let derive () = derive DefineEvery
end

module Related = struct
  type vocabulary = Related_vocabulary.t

  let name = related_handler
  let encode = Related_vocabulary.encode
  let decode = Related_vocabulary.decode

  let roles : Derivation_handler.role list = [
    { role = "identity"; description = "the identity relation" };
    { role = "compose"; description = "the composition of two relations" };
    { role = "converse"; description = "the converse of a relation" };
  ]

  let accept environment ~scope ~type_class:_ ~terms ~facts =
    let a = make_type_variable "α" and b = make_type_variable "β" and c = make_type_variable "γ" in
    let identity, identity_at = typed name environment scope terms "identity" (relation_type (a, a)) in
    let compose, compose_at = typed name environment scope terms "compose"
        (arrows [ relation_type (a, b); relation_type (b, c) ] (relation_type (a, c))) in
    let converse, converse_at = typed name environment scope terms "converse"
        (function_type (relation_type (a, b), relation_type (b, a))) in
    let x = variable "x" a and x' = variable "x'" a and y = variable "y" b and z = variable "z" c in
    let r = variable "R" (relation_type (a, b)) and q = variable "S" (relation_type (b, c)) in
    let identity_rule = rule name environment scope facts ~left:(Syntax.make_applications (identity_at, [ x; x' ]))
        ~right:(Syntax.make_equation (x, x')) in
    let compose_rule = rule name environment scope facts ~left:(Syntax.make_applications (compose_at, [ r; q; x; z ]))
        ~right:(Syntax.make_exists (y, Syntax.make_conjunction (Syntax.make_applications (r, [ x; y ]),
                                                                Syntax.make_applications (q, [ y; z ])))) in
    let converse_rule = rule name environment scope facts ~left:(Syntax.make_applications (converse_at, [ r; y; x ]))
        ~right:(Syntax.make_applications (r, [ x; y ])) in
    { Related_vocabulary.identity; compose; converse; identity_rule; compose_rule; converse_rule }

  let derive vocabulary = derive (DefineRelated vocabulary)
end

(* {1 Comprehensions}

   A comprehension of a certified type is a container in a parameter when
   its predicate is invariant under the host's map: a value of the host
   lies in the comprehension when its image does. It has no constructors,
   so its four operations are adopted together, each checked through the
   representation by the container package, and the request proves the
   invariance. *)

let comprehension_obligation ~resolve (subtype : Subtype.t) ~map =
  let functions, rest = Syntax.destruct_function_type (type_of map) in
  let source, _ = Syntax.destruct_function_type rest in
  let parameter, _ = Syntax.destruct_function_type functions in
  let subtype = Subtype.instantiate (Syntax.type_match subtype.ty source []) subtype in
  let host = snd (Syntax.destruct_function_type (type_of subtype.rep)) in
  Container_comprehension.invariance subtype ~map:(resolve ~hole:parameter host)

let comprehension_roles = [ map_handler, "map"; member_handler, "member"; every_handler, "every"; related_handler, "related" ]

let comprehension ~name ~register_container ~invariance ~facts ~container_operations
    (requested : (Derivation_registry.registration * term option) list) =
  let refuse message = Refusal.refuse ("deriving for " ^ Ident.to_string name ^ ": " ^ message) in
  List.iter (fun ((registration : Derivation_registry.registration), adopted) ->
      if not (List.mem_assoc registration.handler comprehension_roles) then
        refuse (Ident.basename registration.name ^ " is not derived at a comprehension type");
      if Option.is_none adopted then
        refuse ("a comprehension type has no constructors to define " ^ Ident.basename registration.name
                ^ " by; adopt an existing operation with where")) requested;
  let operation handler = match List.find_opt (fun ((registration : Derivation_registry.registration), _) ->
      registration.handler = handler) requested with
    | Some (_, Some operation) -> operation
    | _ ->
        refuse "a comprehension type is a container through its map, membership, universal predicate and relation lift together; ask for all four" in
  let mapping = operation map_handler and member = operation member_handler and every = operation every_handler
  and lifting = operation related_handler in
  let invariance = match invariance with
    | Some invariance -> invariance
    | None -> refuse "prove that the comprehension's predicate is invariant under its host's map, after by" in
  let register = match register_container with
    | Some register -> register
    | None -> refuse "the theory registers no containers" in
  register ~name:(Generated_name.internal "container" name)
    (spec ~datatype:name ~mapping ~lifting ~member ~every ~invariance:(Some invariance) container_operations) ~facts;
  List.map (fun ((registration : Derivation_registry.registration), adopted) ->
      let role = List.assoc registration.handler comprehension_roles in
      registration, { Derivation_handler.instances = []; operations = [ role, Internal_error.expected "the adopted operation" adopted ]; laws = []; facts = [] })
    requested
