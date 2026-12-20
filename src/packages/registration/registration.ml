[@@@warning "+4"]

open Kernel

let handlers : (module Registration_handler.S) list = [ (module Sep_registration); (module Smtlib_registration) ]

let handler name =
  match List.find_opt (fun (module H : Registration_handler.S) -> H.name = name) handlers with
  | Some handler -> handler
  | None ->
      let names = List.map (fun (module H : Registration_handler.S) -> H.name) handlers in
      Refusal.refuse (Printf.sprintf "register: there is no handler %s; %s" name
                  (if names = [] then "no handler is built in"
                   else "the handlers are " ^ String.concat ", " names))

(* Each role written once and known to the handler, and every required
   role written. *)
let check_roles name (roles : Registration_handler.role list) written =
  List.iteri (fun index role ->
      if not (List.exists (fun (expected : Registration_handler.role) -> expected.role = role) roles) then
        Refusal.refuse (Printf.sprintf "register %s: there is no role %s; its roles are %s" name role
                    (String.concat ", " (List.map (fun (role : Registration_handler.role) -> role.role) roles)));
      if List.mem role (List.filteri (fun other _ -> other < index) written) then
        Refusal.refuse (Printf.sprintf "register %s: the role %s is bound twice" name role)) written;
  List.iter (fun (expected : Registration_handler.role) ->
      if expected.required && not (List.mem expected.role written) then
        Refusal.refuse (Printf.sprintf "register %s: the role %s, %s, is not bound" name expected.role expected.description))
    roles

(* A locale's vocabulary over every instance: its terms abstracted over the
   parameters and its facts exported with the assumptions as premises. A
   fact that mentions neither the parameters nor an assumption is a theory
   fact, closed already. *)
let instantiable ~parameters ~assumptions ({terms; facts} : Derivation_registry.bindings) : Derivation_registry.bindings =
  let condition = Syntax.make_conjunctions assumptions in
  let terms = (Derivation_registry.instance_role, condition) :: terms in
  if not (Derivation_registry.conditional ~parameters ~condition) then {terms; facts} else
    let assumed = assume ~context:(Context.of_terms parameters) condition in
    let parts = Logic.conj_parts (List.length assumptions) assumed in
    (* Each fact rests on the one conjoined condition, whichever of the
       assumptions it uses, so that an instance discharges it once. *)
    let export theorem =
      let theorem = List.fold_left2 (fun theorem assumption part ->
          if List.exists (alpha_equal assumption) (hypotheses theorem) then Conversion.cut_hypothesis part theorem
          else theorem) theorem assumptions parts in
      Logic.generalise_list parameters (Logic.discharge condition theorem) in
    {terms = List.map (fun (role, term) -> role, Syntax.make_abstractions (parameters, term)) terms;
     facts = List.map (fun (role, theorem) -> role, export theorem) facts}

let register environment ~scope ~parameters ~assumptions (spec : Derivation_spec.vocabulary) ~facts =
  let (module H) = handler spec.handler in
  if List.exists (fun (role : Registration_handler.role) -> role.role = Derivation_registry.instance_role) H.roles then
    invalid_arg "Registration: a handler names the reserved role instance";
  check_roles H.name H.roles (List.map (fun (binding : Derivation_spec.binding) -> binding.role) spec.bindings);
  let terms = List.map (fun (binding : Derivation_spec.binding) -> binding.role, binding.value) spec.bindings in
  let ({terms; facts} : Derivation_registry.bindings) =
    instantiable ~parameters ~assumptions (H.accept environment ~scope ~parameters ~terms ~facts) in
  let name = Namespace.qualify scope (Ident.of_string H.name) in
  let registry = Environment.derivations environment in
  if Option.is_some (Derivation_registry.find registry name) then
    Refusal.refuse (Printf.sprintf "register %s: %s is registered here already; a namespace or locale registers a handler once"
                H.name (Ident.to_string name));
  let registration = Derivation_registry.registration (Environment.signature environment) ~name ~type_class:None
      ~handler:H.name ~terms ~facts in
  Environment.register_derivation environment registration;
  registration
