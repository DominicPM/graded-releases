[@@@warning "+4"]

(** The resolution of nested datatype arguments to certified containers. *)

open Kernel
open Syntax
open Conversion

(** The type constructors of a nested argument's body, outermost first and
    each once, for which no container interface visible here is registered. *)
let unregistered environment body =
  let registered = List.map (fun (entry : Container_interface_registry.entry) -> fst (destruct_type entry.value_type))
      (Container_interface_registry.entries (Environment.container_interfaces environment)) in
  let rec heads ty =
    if is_type_variable ty then []
    else let name, arguments = destruct_type ty in name :: List.concat_map heads arguments in
  List.fold_left (fun found name ->
      if List.mem name found || List.mem name registered then found else found @ [ name ]) [] (heads body)

(** Refuse a nested argument's body for [reason]. Where [providers] names
    theories, not imported here, that register a container interface for a
    type constructor of the body that has none here, the refusal names them
    as the import it needs; otherwise it gives [advice]. *)
let uncertified ?(providers = fun _ -> []) environment body ~reason ~advice =
  let named = List.filter_map (fun name -> match providers name with
      | [] -> None
      | owners -> Some (name, List.filteri (fun index _ -> index < 3) owners)) (unregistered environment body) in
  match named with
  | [] -> Refusal.refuse (reason ^ advice)
  | named ->
      Refusal.refuse (reason ^ String.concat "" (List.map (fun (name, owners) ->
          Printf.sprintf "; no certified container for %s is in scope: %s %s one, which is not imported here: import it"
            name (String.concat ", " (List.map Theory_name.to_string owners))
            (if List.length owners = 1 then "registers" else "register")) named))

(** Refuse a term that mentions a constant of a construction's internal
    namespace, saying which operation of the layer it is. *)
let require_public ?providers environment body ~shown ~role term =
  match Container_layer.internal_constant term with
  | None -> ()
  | Some internal ->
      uncertified ?providers environment body
        ~reason:("data: the " ^ role ^ " of the nested argument type " ^ shown
                 ^ " is not public: it mentions " ^ internal)
        ~advice:"; derive or register its container with deriving (map, member, every, related)"

(** A type as a key, its hole marked so that the key does not depend on
    what the hole is called. *)
let rec type_key ~hole ty =
  if is_type_variable ty then if type_equal ty hole then "?" else "'" ^ destruct_type_variable ty
  else
    let name, arguments = destruct_type ty in
    name ^ "(" ^ String.concat "," (List.map (type_key ~hole) arguments) ^ ")"

(** [⊢ ∀f g value. map g (map f value) = map (λx. g (f x)) value] for the
    public map, from the container map's composition law: each map of the
    law is the public one at its own types by [map_law], and the statement
    is then beta-normalised. *)
let composition ~hole ~map_law law =
  let open Logic in
  let variables, body = strip_forall (conclusion law) in
  let f, g, value = match variables with
    | [ f; g; value ] -> f, g, value
    | _ -> Internal_error.violated "a composition law over other than two functions and a value" in
  let target = snd (destruct_function_type (type_of f)) and result = snd (destruct_function_type (type_of g)) in
  let composite = operand (operator (right_side body)) in
  let at substitution = instantiate_type_variables substitution map_law in
  let inner = specialise_list [ f; value ] map_law in
  let outer = specialise_list [ g; right_side (conclusion inner) ]
      (at [ target, to_type_variable hole; result, to_type_variable target ]) in
  let direct = specialise_list [ composite; value ] (at [ result, to_type_variable target ]) in
  let applied = apply_to_term (operator (left_side (conclusion outer))) inner in
  let chain = transitivity applied (transitivity outer (transitivity (specialise_list variables law) (sym direct))) in
  conversion_rule beta_normalise_conversion (generalise_list variables chain)

(** The laws of the public operations that the deriving handlers reason
    with: the identity, congruence, membership-of-an-image and
    universal-predicate laws, each the container's own law stated through
    the public operations by their laws, and beta-normal. *)
let public_laws ~hole container (mapping : Container_map.t) ~map ~map_law ~every ~every_law ~member ~member_law =
  let target = mapping.target_parameter in
  let to_hole = [ hole, to_type_variable target ] and to_target = [ target, to_type_variable hole ] in
  let body = (container : Container.t).presentation.value_type in
  let rules = [ map_law; instantiate_type_variables to_hole map_law; member_law;
                instantiate_type_variables to_target member_law; every_law ] in
  let law fact statement =
    conversion_rule beta_normalise_conversion (Container_proof.by_unfolding rules statement fact) in
  let variable name ty = make_variable (name, ty) in
  let value = variable "value" body in
  let f = variable "f" (make_function_type (hole, target)) and g = variable "g" (make_function_type (hole, target)) in
  let x = variable "x" hole and y = variable "y" target in
  let predicate = variable "P" (make_function_type (hole, prop_type)) in
  let member_of element value = make_applications (member, [ element; value ]) in
  let identity =
    law (Container_map.identity_law container mapping)
      (make_forall (value, make_equation (
           make_applications (Kernel.instantiate to_hole map, [ make_abstraction (x, x); value ]), value))) in
  let congruence =
    law (Container_map.member_congruence container mapping)
      (make_iterated_forall ([ f; g; value ], make_implication (
           make_forall (x, make_implication (member_of x value,
                                             make_equation (make_application (f, x), make_application (g, x)))),
           make_equation (make_applications (map, [ f; value ]), make_applications (map, [ g; value ]))))) in
  let member_map =
    law (Container_map.member_map container mapping)
      (make_iterated_forall ([ f; y; value ], make_equation (
           make_applications (Kernel.instantiate to_target member, [ y; make_applications (map, [ f; value ]) ]),
           make_exists (x, make_conjunction (member_of x value, make_equation (y, make_application (f, x))))))) in
  let every_member =
    law (Container.every_member container) (make_iterated_forall ([ predicate; value ], make_equation (
        make_applications (every, [ predicate; value ]),
        make_forall (x, make_implication (member_of x value, make_application (predicate, x)))))) in
  identity, congruence, member_map, every_member

(** The laws of the public relation lift [related], from the live
    parameter [hole] to the map's target, that the deriving handlers reason
    with: equality, converse, composition, membership, guarded monotonicity
    and fusion with the map on either side, each the container's own law
    stated through the public operations by their laws. A third element type
    is fresh. *)
let public_relation ~hole container (mapping : Container_map.t) ~map ~map_law ~member ~member_law (related, related_law) =
  let open Syntax in
  let target = mapping.target_parameter in
  let final = Container.fresh_element ~avoid:[ target ] ~name:"γ" container in
  let body = (container : Container.t).presentation.value_type in
  (* The relation lift from [first] to [second], each the hole, the target
     or the third type, with its law. *)
  let at first second = [ first, to_type_variable hole; second, to_type_variable target ] in
  let lift first second = Kernel.instantiate (at first second) related in
  let pairs = [ hole, target; hole, hole; target, hole; target, final; hole, final; final, target; final, hole ] in
  let rules = List.map (fun (first, second) -> instantiate_type_variables (at first second) related_law) pairs
              @ [ map_law; member_law; instantiate_type_variables [ target, to_type_variable hole ] member_law ] in
  let law fact statement =
    Conversion.conversion_rule Conversion.beta_normalise_conversion (Container_proof.by_unfolding rules statement fact) in
  let variable name ty = make_variable (name, ty) in
  let value_at ty = substitute_types [ ty, to_type_variable hole ] body in
  let relation_type first second = make_function_type (first, make_function_type (second, prop_type)) in
  let applied relation arguments = make_applications (relation, arguments) in
  let x = variable "x" hole and y = variable "y" target and z = variable "z" final in
  let a = variable "a" hole and b = variable "b" hole in
  let left = variable "left" body and right = variable "right" (value_at target) and other = variable "other" (value_at final) in
  let r = variable "R" (relation_type hole target) and q = variable "S" (relation_type hole target) in
  let s = variable "S" (relation_type target final) in
  let left' = variable "right" body in
  let related_equality =
    law (Container.related_equality container) (make_iterated_forall ([ left; left' ], make_equation (
        applied (lift hole hole) [ make_abstractions ([ a; b ], make_equation (a, b)); left; left' ],
        make_equation (left, left')))) in
  let related_converse =
    law (Container.related_converse ~target container) (make_iterated_forall ([ r; left; right ], make_equation (
        applied (lift target hole) [ make_abstractions ([ y; x ], applied r [ x; y ]); right; left ],
        applied (lift hole target) [ r; left; right ]))) in
  let related_compose =
    law (Container.related_compose ~target ~final container) (make_iterated_forall ([ r; s; left; right; other ],
        make_implication (applied (lift hole target) [ r; left; right ], make_implication (
          applied (lift target final) [ s; right; other ],
          applied (lift hole final) [ make_abstractions ([ x; z ], make_exists (y, make_conjunction (
              applied r [ x; y ], applied s [ y; z ]))); left; other ])))) in
  let member_at ty = Kernel.instantiate [ ty, to_type_variable hole ] member in
  let related_member =
    law (Container.related_member ~target container) (make_iterated_forall ([ r; left; right; x ], make_implication (
        applied (lift hole target) [ r; left; right ], make_implication (applied member [ x; left ],
          make_exists (y, make_conjunction (applied (member_at target) [ y; right ], applied r [ x; y ])))))) in
  let related_mono_member =
    law (Container.related_mono_member ~target container) (make_iterated_forall ([ r; q; left; right ], make_implication (
        make_iterated_forall ([ x; y ], make_implication (applied member [ x; left ], make_implication (
          applied (member_at target) [ y; right ], make_implication (applied r [ x; y ], applied q [ x; y ])))),
        make_implication (applied (lift hole target) [ r; left; right ], applied (lift hole target) [ q; left; right ])))) in
  let f = variable "f" (make_function_type (hole, target)) and value = variable "value" body in
  let mapped = applied map [ f; value ] in
  let related_map_left =
    let q = variable "Q" (relation_type target final) in
    law (Container_map.related_map_left ~final container mapping) (make_iterated_forall ([ q; f; value; other ],
        make_equation (applied (lift target final) [ q; mapped; other ],
          applied (lift hole final) [ make_abstractions ([ x; z ], applied q [ make_application (f, x); z ]); value; other ])))
  and related_map_right =
    let q = variable "Q" (relation_type final target) in
    law (Container_map.related_map_right ~final container mapping) (make_iterated_forall ([ q; f; value; other ],
        make_equation (applied (lift final target) [ q; other; mapped ],
          applied (lift final hole) [ make_abstractions ([ z; x ], applied q [ z; make_application (f, x) ]); other; value ]))) in
  Datatype_registry.relation ~related ~related_law ~related_equality ~related_converse ~related_compose ~related_member
    ~related_mono_member ~related_map_left ~related_map_right

(** The optional operations of the interface registered for [body] at
    [hole], where [body] is a type with [hole] among its arguments, at the
    nested argument's [target]. *)
let optional_operations environment ~hole ~target body =
  let registry = Environment.container_interfaces environment in
  match Container_interface_registry.find registry ~value_type:body ~parameter:hole with
  | exception (Refusal.Refused _ | Invalid_argument _) -> None, None, None
  | None -> None, None, None
  | Some entry ->
      let at kind = Container_interface_registry.instance entry kind ~value_type:body ~target_parameter:target in
      at Equal_by, at Compare_by, at Total

(** The membership [member] of a nested argument at the constructors of
    its body, as {!Datatype_registry.nesting} states it, where the body is
    a registered datatype with a registered interface at [hole]: for each
    constructor whose fields are of the hole, of the body itself, or
    mention no hole, the statement proved by rewriting both its sides with
    the interface's membership equations to one normal form. A constructor
    at which they meet in no normal form has none, nor has any constructor
    of another body. *)
let member_equations environment ~hole ~member body =
  let registry = Environment.container_interfaces environment in
  let entry = match Container_interface_registry.find registry ~value_type:body ~parameter:hole with
    | entry -> entry
    | exception (Refusal.Refused _ | Invalid_argument _) -> None in
  match entry, Datatype_registry.declared_at (Environment.datatypes environment) body with
  | Some entry, Some datatype when entry.member_equations <> [] ->
      (match Matching.match_type datatype.ty body [] with
       | exception Matching.Match_miss _ -> []
       | types ->
          let normal = Rewrite.rewrite_conversion entry.member_equations in
          let y = make_variable ("y", hole) in
          let rec fields ty = function
            | [] -> []
            | _ :: rest -> (match as_function_type ty with
                | Some (domain, range) -> domain :: fields range rest
                | None -> []) in
          List.filter_map (fun (constructor : Datatype_registry.constructor) ->
              let constant = Kernel.instantiate types constructor.constant in
              let variables = List.fold_left (fun chosen ty ->
                  chosen @ [variant (y :: chosen) (make_variable ("x", ty))]) []
                  (fields (type_of constant) constructor.arguments) in
              let disjunct field =
                if type_equal (type_of field) hole then Some (Some (make_equation (y, field)))
                else if type_equal (type_of field) body then Some (Some (make_applications (member, [ y; field ])))
                else if type_member hole (type_variables (type_of field)) then None
                else Some None in
              let disjuncts = List.map disjunct variables in
              if List.exists Option.is_none disjuncts then None
              else
                let statement = make_equation (make_applications (member, [ y; make_applications (constant, variables) ]),
                    match List.filter_map Option.join disjuncts with
                    | [] -> falsity_term
                    | disjuncts -> make_disjunctions disjuncts) in
                match normal (left_side statement), normal (right_side statement) with
                | left, right when alpha_equal (right_side (conclusion left)) (right_side (conclusion right)) ->
                    Some (Logic.generalise_list (y :: variables) (transitivity left (sym right)))
                | _ -> None
                | exception Refusal.Refused _ -> None) datatype.constructors)
  | _ -> []

(** Whether the signature still admits every term and law of a layer. *)
let admitted signature (nesting : Datatype_registry.nesting) =
  List.for_all (Signature.admits signature)
    ([ nesting.container.admissibility; nesting.container.representation; nesting.contents_map; nesting.injective;
      nesting.lift; nesting.injective_on; nesting.lift_on; nesting.related_map; nesting.map_law; nesting.every_law; nesting.member_law;
      nesting.composition; nesting.identity; nesting.congruence; nesting.member_map; nesting.every_member ]
     @ nesting.member_equations @ nesting.paths
     @ List.concat_map (fun (operation : Container_interface_registry.operation) -> operation.laws)
       (List.filter_map Fun.id [ nesting.equal_by; nesting.compare_by; nesting.total ])
     @ (match nesting.relation with Ok relation -> Datatype_registry.relation_laws relation | Error _ -> []))
  && List.for_all (Signature.admits_term signature)
    ([ nesting.mapping; nesting.map; nesting.every; nesting.member ]
     @ (match nesting.relation with Ok relation -> [ relation.related ] | Error _ -> [])
     @ List.map (fun (operation : Container_interface_registry.operation) -> operation.constant)
       (List.filter_map Fun.id [ nesting.equal_by; nesting.compare_by; nesting.total ]))

module Make (D : Datatype.Package) (Unit : Unit_representation.S) (Tuple : Tuple.S) = struct
  module Layers = Container_layer.Make (D) (Unit) (Tuple)

  let certify ?providers environment ~name ~hole body =
    let shown = Printer.string_of_type_in (Printer.options (Environment.syntax environment)) Namespace.empty body in
    let layer = try Layers.create environment ~name ~parameter:hole body with Refusal.Refused {reason = message; _} ->
      uncertified ?providers environment body ~advice:""
        ~reason:("data: the nested argument type " ^ shown ^ " has no certified container: " ^ message) in
    let container = layer.container and mapping = layer.mapping in
    let map, map_law = Container_layer.public_map layer in
    require_public ?providers environment body ~shown ~role:"map" map;
    let every, every_law = Container_layer.tidy layer.every layer.every_law
    and member, member_law = Container_layer.tidy layer.member layer.member_law in
    require_public ?providers environment body ~shown ~role:"universal predicate" every;
    require_public ?providers environment body ~shown ~role:"membership" member;
    let identity, congruence, member_map, every_member =
      public_laws ~hole container mapping ~map ~map_law ~every ~every_law ~member ~member_law in
    let equal_by, compare_by, total = optional_operations environment ~hole ~target:mapping.target_parameter body in
    (* A relation lift proved exact and public; without one, deriving a
       relation lift through this container is refused. *)
    let relation = match Deferred.force layer.relation with
      | Ok ((related, _) as relation) ->
          (match Container_layer.internal_constant related with
           | Some internal -> Error ("its relation lift is not public: it mentions " ^ internal)
           | None -> Ok (public_relation ~hole container mapping ~map ~map_law ~member ~member_law relation))
      | Error reason -> Error reason in
    Datatype_registry.nesting ~equal_by ~compare_by ~total ~relation ~identity ~congruence ~member_map ~every_member ~container ~mapping:mapping.constant ~target:mapping.target_parameter
      ~contents_map:(Container_map.contents_map container mapping) ~injective:(Container_map.injective container mapping)
      ~lift:(Container_map.lift container mapping) ~injective_on:(Container_map.injective_on container mapping)
      ~lift_on:(Container_map.lift_on container mapping) ~related_map:(Container_map.related_map container mapping)
      ~map ~map_law ~every ~every_law ~member ~member_law
      ~member_equations:(member_equations environment ~hole ~member body)
      ~composition:(composition ~hole ~map_law (Container_map.composition_law container mapping))
      ~paths:[ Tuple.Product.fst_pair; Tuple.Product.snd_pair ]

  let resolve ?providers environment ~name ~hole ~sort:_ body = certify ?providers environment ~name ~hole body

  (* A nested argument's body up to the name of its hole, with the optional
     operations registered for it so far, since a later declaration or
     import may register more. *)
  let key environment ~hole body =
    let optional =
      let equal_by, compare_by, total = optional_operations environment ~hole ~target:hole body in
      List.map (fun (operation : Container_interface_registry.operation) -> fst (destruct_constant operation.constant))
        (List.filter_map Fun.id [ equal_by; compare_by; total ]) in
    String.concat "/" (type_key ~hole body :: destruct_type_variable hole :: optional)

  (* Every layer certified under a key, newest first. Branches of one
     elaboration may share the table, from several domains, but a layer
     certified on one branch is never admitted on another, and along one
     branch a key's layer, once admitted, is reused rather than certified
     again: so at most one is admitted, and it is the one an elaboration of
     that branch alone would certify. *)
  let scoped () =
    let lock = Mutex.create () and table = Hashtbl.create 16 in
    (module struct
      let resolve ?providers environment ~name ~hole ~sort:_ body =
        let key = key environment ~hole body in
        let signature = Environment.signature environment in
        let certified = Mutex.protect lock (fun () -> Option.value ~default:[] (Hashtbl.find_opt table key)) in
        match List.find_opt (admitted signature) certified with
        | Some nesting -> nesting
        | None ->
            let nesting = certify ?providers environment ~name ~hole body in
            Mutex.protect lock (fun () ->
                Hashtbl.replace table key (nesting :: Option.value ~default:[] (Hashtbl.find_opt table key)));
            nesting
    end : Datatype.Nesting)
end
