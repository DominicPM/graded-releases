[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering

module Types = Map.Make (struct type t = simple_type let compare = type_compare end)

type lowering = {
  context : Native_lowering.t;
  unsigned : simple_type -> bool;
  representation : simple_type -> Datatype_layout.group;
  values : (term * Layout.destination) list;
}

let check lowering =
  let context = lowering.context in
  let control = control context in
  let datatype_groups = Datatype_layout.groups (datatype_layout context) in
  let path = Layout.qualified ~separator:"::" in
  let public_types = ref Types.empty in
  let rank = function Layout.Private -> 0 | Crate -> 1 | Public -> 2 in
  let rec expose (audience : Layout.destination) required pending = match pending with
    | [] -> ()
    | source :: rest when Option.value ~default:0 (Types.find_opt source !public_types) >= required -> expose audience required rest
    | source :: rest ->
        Search_control.step control;
        public_types := Types.add source required !public_types;
        match source with
        | Type_variable _ -> expose audience required rest
        | _ when type_equal source prop_type -> expose audience required rest
        | _ when Option.is_some (carrier context source) -> expose audience required (Internal_error.expected "carrier" (carrier context source) :: rest)
        | _ when lowering.unsigned source -> expose audience required rest
        | _ when opaque_quotient context source -> expose audience required rest
        | _ when native_natural context source -> expose audience required rest
        | _ when Option.is_some (codata context source) -> expose audience required rest
        | Type_application (_, arguments, _) when Option.is_some (native_codata context source) ->
            expose audience required (arguments @ codata_fields context source @ rest)
        | Type_application (symbol, children, _) when symbol_equal symbol Syntax.function_symbol -> expose audience required (children @ rest)
        | Type_application _ ->
            let group = lowering.representation source in
            let destination = group.binding.destination in
            (* A private item at the crate root is accessible in every
               descendant module, so it covers a crate-visible signature. *)
            let root_private = destination.visibility = Layout.Private && destination.modules = [] in
            if rank destination.visibility < required && not (required = 1 && root_private) then
              refuse Problem.FunctionalVisibility
                ("Rust declaration " ^ path audience ^ " exposes datatype " ^ path destination ^
                 " to " ^ (if required = 2 then "external users" else "the whole crate") ^
                 ", but the datatype has requested " ^ Layout.visibility_name destination.visibility ^
                 " visibility; explicitly widen the datatype or narrow the API's visibility");
            let arguments = match group.binding.scheme, source with
              | Some _, Type_application (_, arguments, _) -> arguments
              | Some _, Type_variable _ | None, _ -> [] in
            let fields = List.concat_map (fun ((constructor : Functional_ir.constructor), _, _) -> constructor.fields) group.constructors in
            expose audience required (arguments @ fields @ rest) in
  List.iter (fun (constant, (destination : Layout.destination)) -> if rank destination.visibility > 0 then
      blaming context constant (fun () -> expose destination (rank destination.visibility) [type_of constant])) lowering.values;
  List.iter (fun (group : Datatype_layout.group) -> if rank group.binding.destination.visibility > 0 then
      within context group (fun () -> expose group.binding.destination (rank group.binding.destination.visibility) [group.ty])) datatype_groups
