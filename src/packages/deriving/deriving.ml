[@@@warning "+4"]

let handlers : (module Derivation_handler.S) list =
  [ (module Equality_derivation); (module Order_derivation); (module Finite_index_derivation); (module Functor_derivation.Map);
    (module Functor_derivation.Member); (module Functor_derivation.Every); (module Functor_derivation.Related);
    (module Size_derivation); (module Discriminator_derivation); (module Choice_derivation) ]

let handler name =
  match List.find_opt (fun (module H : Derivation_handler.S) -> H.name = name) handlers with
  | Some handler -> handler
  | None ->
      Refusal.refuse (Printf.sprintf "derivation: there is no handler %s; the handlers are %s" name
                  (String.concat ", " (List.map (fun (module H : Derivation_handler.S) -> H.name) handlers)))

let register environment ~scope ~type_class (spec : Derivation_spec.registration) ~facts =
  let (module H) = handler spec.handler in
  let written = List.map (fun (binding : Derivation_spec.binding) -> binding.role) spec.bindings in
  List.iteri (fun index role ->
      if not (List.exists (fun (expected : Derivation_handler.role) -> expected.role = role) H.roles) then
        Refusal.refuse (Printf.sprintf "derivation %s: %s has no role %s; its roles are %s" (Ident.basename spec.name) H.name role
                    (String.concat ", " (List.map (fun (role : Derivation_handler.role) -> role.role) H.roles)));
      if List.mem role (List.filteri (fun other _ -> other < index) written) then
        Refusal.refuse (Printf.sprintf "derivation %s: the role %s is bound twice" (Ident.basename spec.name) role)) written;
  List.iter (fun (expected : Derivation_handler.role) ->
      if not (List.mem expected.role written) then
        Refusal.refuse (Printf.sprintf "derivation %s: the role %s, %s, is not bound" (Ident.basename spec.name)
                    expected.role expected.description)) H.roles;
  let terms = List.map (fun (binding : Derivation_spec.binding) -> binding.role, binding.value) spec.bindings in
  let {Derivation_registry.terms; facts} : Derivation_registry.bindings =
    H.encode (H.accept environment ~scope ~type_class ~terms ~facts) in
  let registration = Derivation_registry.registration (Environment.signature environment) ~name:spec.name
      ~type_class:spec.type_class ~handler:H.name ~terms ~facts in
  Environment.register_derivation environment registration;
  registration

(* The comprehension a request's type names, when it is not a datatype. *)
let comprehension environment name =
  match Datatype.datatype_opt environment name with
  | Some _ -> None
  | None ->
      let signature = Environment.signature environment in
      Option.bind (Kernel.type_symbol_opt signature (Ident.to_string name)) (Subtype.declared signature)

(* The optional operations of a container interface, by the names a request
   binds them to. *)
let container_kinds = Container_interface_registry.[ Equal_by; Compare_by; Total ]

let container_operation role =
  List.find_opt (fun kind -> Container_interface_registry.kind_name kind = role) container_kinds

let resolve_registrations environment ~scope (request : Derivation_spec.request) =
  let registry = Environment.derivations environment in
  let resolve written =
    match Namespace.resolve scope ~exists:(fun name -> Option.is_some (Derivation_registry.find registry (Ident.of_string name)))
            written with
    | Some name -> Internal_error.expected "the derivation" (Derivation_registry.find registry name)
    | None ->
        Refusal.refuse (Printf.sprintf "deriving: no derivation of %s is registered; declare an instance or define the operation instead"
                    (Ident.to_string written)) in
  let registrations = List.map (fun (written, _) ->
      let registration = resolve written in
      if not (List.exists (fun (module H : Derivation_handler.S) -> H.name = registration.Derivation_registry.handler) handlers)
      then Refusal.refuse (Printf.sprintf "deriving: %s registers the vocabulary of %s, which derives nothing"
                       (Ident.to_string written) registration.handler);
      registration) request.derivations in
  let adopted (registration : Derivation_registry.registration) =
    List.find_map (fun ((written, _), (other : Derivation_registry.registration)) ->
        if Ident.to_string other.name = Ident.to_string registration.name then
          List.find_map (fun (binding : Derivation_spec.binding) ->
              if binding.role = Ident.to_string written then Some binding.value else None) request.bindings
        else None) (List.combine request.derivations registrations) in
  List.map (fun registration -> registration, adopted registration) registrations

let obligation environment ~scope ~resolve (request : Derivation_spec.request) =
  match comprehension environment request.datatype with
  | None ->
      Refusal.refuse (Printf.sprintf "deriving: %s is a datatype, and only a comprehension type's derivations take a proof"
                  (Ident.to_string request.datatype))
  | Some subtype ->
      match List.find_map (fun ((registration : Derivation_registry.registration), adopted) ->
          if registration.handler = Functor_derivation.Map.name then adopted else None)
          (resolve_registrations environment ~scope request) with
      | Some map -> Functor_derivation.comprehension_obligation ~resolve subtype ~map
      | None -> Refusal.refuse "deriving: a comprehension type's proof is of its map's invariance; adopt a map with where"

let derive ?invariance environment ~scope ~type_class ~define_instance ~tuple ~register_container ~containers ~facts
    (request : Derivation_spec.request) =
  let subtype = comprehension environment request.datatype in
  if Option.is_none subtype && Option.is_some invariance then
    Refusal.refuse (Printf.sprintf "deriving: %s is a datatype, and only a comprehension type's derivations take a proof"
                (Ident.to_string request.datatype));
  let datatype = lazy (Datatype.datatype environment request.datatype) in
  let requested = resolve_registrations environment ~scope request in
  let registrations = List.map fst requested in
  let container_operations = List.filter_map (fun (binding : Derivation_spec.binding) ->
      Option.map (fun kind -> kind, binding.value) (container_operation binding.role)) request.bindings in
  List.iter (fun (binding : Derivation_spec.binding) ->
      if not (List.exists (fun (written, _) -> Ident.to_string written = binding.role) request.derivations
              || Option.is_some (container_operation binding.role)) then
        Refusal.refuse (Printf.sprintf "deriving: where binds %s, which is neither a derivation asked for nor an operation of a container interface (%s)"
                    binding.role (String.concat ", " (List.map Container_interface_registry.kind_name container_kinds))))
    request.bindings;
  (* An optional container operation is recorded only with an interface the
     request registers. The registration waits until every derivation of
     the request is made, so that one defining an optional operation, as
     the derivation of equality defines [equal_by], records it with the
     interface. *)
  let pending = ref None and offered = ref [] in
  let register_container = Option.map (fun register environment ~name spec ~facts ->
      pending := Some (register environment, name, spec, facts)) register_container in
  let container () = Option.map (fun (_, _, spec, equations) ->
      { Derivation_handler.spec; equations;
        offer = (fun kind operation laws -> offered := (kind, operation, laws) :: !offered) }) !pending in
  let registers products =
    (match !pending with
     | Some (register, name, spec, facts) ->
         let spec = List.fold_left (fun (spec : Container_interface_spec.t) (kind, operation, _) ->
             match (kind : Container_interface_registry.kind) with
             | Equal_by -> { spec with equal_by = Some operation }
             | Compare_by -> { spec with compare_by = Some operation }
             | Total -> { spec with total = Some operation }) spec (List.rev !offered) in
         register ~name spec ~facts:(facts @ List.concat_map (fun (_, _, laws) -> laws) (List.rev !offered))
     | None ->
         if container_operations <> [] then
           Refusal.refuse (Printf.sprintf "deriving: %s %s an operation of a container interface, which this request does not register; adopt or derive map, member, every and related at one live parameter with it"
                       (String.concat ", " (List.map (fun (kind, _) -> Container_interface_registry.kind_name kind) container_operations))
                       (if List.length container_operations = 1 then "is" else "are")));
    products in
  let adopted (registration : Derivation_registry.registration) = List.assq registration requested in
  List.iteri (fun index (registration : Derivation_registry.registration) ->
      if List.exists (fun (other : Derivation_registry.registration) -> Ident.to_string other.name = Ident.to_string registration.name)
           (List.filteri (fun other _ -> other < index) registrations) then
        Refusal.refuse ("deriving: " ^ Ident.basename registration.name ^ " is asked for twice")) registrations;
  let record ((registration : Derivation_registry.registration), (product : Derivation_handler.product)) =
    Environment.record_derivation environment
      (Derivation_registry.result (Environment.signature environment) ~derivation:registration.name
         ~datatype:request.datatype
         ~instance:(Option.map (fun (_, (instance : Type_class.instance)) -> instance.name)
                      (List.nth_opt (List.rev product.instances) 0))
         ~operations:product.operations ~laws:product.laws) in
  Environment.transaction environment (fun () ->
    if Option.is_some subtype then begin
      List.iter (fun (registration : Derivation_registry.registration) ->
          if Option.is_some (Derivation_registry.made (Environment.derivations environment)
                               ~derivation:registration.name ~datatype:request.datatype) then
            Refusal.refuse (Printf.sprintf "deriving: %s is already derived for %s" (Ident.basename registration.name)
                        (Ident.to_string request.datatype))) registrations;
      let products = Functor_derivation.comprehension ~name:request.datatype
          ~register_container:(Option.map (fun register -> register environment) register_container) ~invariance ~facts
          ~container_operations requested in
      List.iter record products;
      registers products
    end else
    let datatype = Lazy.force datatype in
    (* A derivation sees one sort, whose siblings would be plain fields
       asking for instances that do not exist yet. *)
    Option.iter (fun (group : Datatype_registry.group) ->
        let name ty = Ident.basename (Ident.of_string (fst (Syntax.destruct_type ty))) in
        let own = Ident.basename request.datatype in
        let siblings = List.filter (fun sibling -> sibling <> own) (List.map name group.sorts) in
        Refusal.refuse (Printf.sprintf "deriving %s for %s: %s is declared together with %s; types declared together derive nothing"
                    (String.concat ", " (List.map (fun (written, _) -> Ident.basename written) request.derivations))
                    own own (String.concat ", " siblings))) datatype.group;
    (* The derivations that make a container interface come first. *)
    let makes_container (registration : Derivation_registry.registration) =
      List.mem registration.handler Functor_derivation.[ Map.name; Member.name; Every.name; Related.name ] in
    let ordered = List.filter makes_container registrations @ List.filter (fun registration -> not (makes_container registration)) registrations in
    let products = List.map (fun (registration : Derivation_registry.registration) ->
        (match Derivation_registry.made (Environment.derivations environment) ~derivation:registration.name
                 ~datatype:request.datatype with
         | Some _ -> Refusal.refuse (Printf.sprintf "deriving: %s is already derived for %s"
                                 (Ident.basename registration.name) (Ident.to_string request.datatype))
         | None -> ());
        let (module H) = handler registration.handler in
        let context = { Derivation_handler.environment; datatype; name = request.datatype; scope; derivation = registration.name;
                        type_class = Option.map type_class registration.type_class; type_class_of = type_class;
                        bound = Option.value ~default:World.intuitionistic request.bound; define_instance; tuple;
                        adopted = adopted registration; facts;
                        register_container = Option.map (fun register -> register environment) register_container;
                        container_operations; container = container ();
                        containers = Option.map (fun resolve -> resolve environment) containers } in
        let product = try H.derive (H.decode registration) context with
          | Definition.Not_structural { calls; unfolding_limit; _ } ->
              Refusal.refuse (Printf.sprintf "deriving %s for %s: the operation it defines is not structurally recursive: %s"
                          (Ident.basename registration.name) (Ident.basename request.datatype)
                          (Definition.not_structural_message environment ~calls ~unfolding_limit)) in
        record (registration, product);
        registration, product) ordered in
    registers (List.map (fun registration -> registration, List.assq registration products) registrations))
