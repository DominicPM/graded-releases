[@@@warning "+4"]

open Graded
open Kernel
open Syntax

(* The one registration of a class derived by the [lexicographic_order]
   handler, with the registry recording where it was made. *)
let registration theory =
  let registry = Environment.derivations (Environment.create (Theory.environment theory)) in
  match List.filter (fun (registration : Derivation_registry.registration) ->
      registration.handler = Order_derivation.name && Option.is_some registration.type_class)
      (Derivation_registry.registrations registry) with
  | [registration] -> Some (registry, registration)
  | _ -> None

(* Whether the selected natural comparison is the operation of the class's
   canonical instance at the naturals, compared by kernel identity. *)
let natural_agrees theory (input : Functional_native.input) type_class =
  let catalogue = Functional_operation.naturals input.source.operations in
  match List.find_opt (fun operation -> Natural_operation.kind operation = Compare)
          (Natural_operation.operations catalogue),
        Class_registry.find_at (Environment.classes (Environment.create (Theory.environment theory)))
          ~type_class nat_type with
  | Some comparison, Some instance ->
      let head = fst (strip_applications (Natural_operation.source comparison)) in
      List.exists (fun (reduction : Theory.instance_reduction) ->
          Ident.to_string reduction.instance_name = Ident.to_string instance.name &&
          List.exists (term_equal head) reduction.operation_constants)
        (Theory.instance_reductions theory)
  | _ -> false

(* The declared position of a constructor among a group's constructors. *)
let before (group : Datatype_layout.group) first second =
  let constants = List.map (fun ((constructor : Functional_ir.constructor), _, _) -> constructor.constant) group.constructors in
  match List.find_index (term_equal first) constants, List.find_index (term_equal second) constants with
  | Some first, Some second -> first < second
  | _ -> false

let representation_agrees (group : Datatype_layout.group) = match group.binding.representation with
  | None | Some (Variant | Record _ | Tuple) -> true
  | Some (Native_boolean {false_constructor; true_constructor}) -> before group false_constructor true_constructor
  | Some (Native_option {none_constructor; some_constructor}) -> before group none_constructor some_constructor
  | Some (Native_list {nil_constructor; cons_constructor}) -> before group nil_constructor cons_constructor
  | Some (Native_array _) -> true

let agreeing ?control ~natural (input : Functional_native.input) layout =
  let control = Search_control.resolve control in
  let theory = input.source.theory in
  match registration theory with
  | None -> []
  | Some (registry, registration) ->
      let type_class = Internal_error.expected "registration.type_class" registration.type_class in
      let natural = natural && natural_agrees theory input type_class in
      let derived (group : Datatype_layout.group) = match group.ty with
        | Type_application (symbol, _, _) ->
            Option.is_some (Derivation_registry.made registry ~derivation:registration.name
                              ~datatype:(Ident.of_string symbol.name))
        | Type_variable _ -> false in
      let candidates = List.filter (fun group -> derived group && representation_agrees group)
          (Datatype_layout.groups layout) in
      let ordered groups field =
        Search_control.step control;
        if natural && type_equal field nat_type then true
        else match field with
          | Type_variable _ -> true
          | Type_application _ -> match Datatype_layout.find layout field with
            | Some group -> List.memq group groups
            | None -> false in
      (* A generic group is ordered at each of its actual instances by the
         orders of their arguments, which must agree in turn. *)
      let arguments (group : Datatype_layout.group) = match group.binding.scheme with
        | None -> []
        | Some _ -> List.concat_map (fun (instance : Functional_ir.datatype) -> match instance.ty with
            | Type_application (_, arguments, _) -> arguments
            | Type_variable _ -> []) group.instances in
      let rec stable groups =
        let kept = List.filter (fun (group : Datatype_layout.group) ->
            List.for_all (ordered groups) (arguments group) &&
            List.for_all (fun ((constructor : Functional_ir.constructor), _, _) ->
                List.for_all (ordered groups) constructor.fields) group.constructors) groups in
        if List.length kept = List.length groups then groups else stable kept in
      stable candidates
