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
  let public_types = ref Types.empty in
  let rec expose = function
    | [] -> ()
    | source :: pending when Types.mem source !public_types -> expose pending
    | source :: pending ->
        Search_control.step control;
        public_types := Types.add source () !public_types;
        if lowering.unsigned source then expose pending else match carrier context source with Some host -> expose (host :: pending) | None ->
        match native_codata context source with Some (_, arguments) -> expose (arguments @ codata_fields context source @ pending) | None ->
        if type_equal source prop_type || opaque_quotient context source || native_natural context source
           || Option.is_some (codata context source)
        then expose pending else match source with
        | Type_variable _ -> expose pending
        | Type_application (symbol, children, _) when symbol_equal symbol Syntax.function_symbol -> expose (List.rev_append children pending)
        | Type_application _ ->
            let group = lowering.representation source in
            if group.binding.destination.visibility <> Layout.Public then
              refuse Problem.FunctionalVisibility "a public OCaml signature or constructor exposes a private datatype";
            let arguments = match group.binding.scheme, source with
              | Some _, Type_application (_, arguments, _) -> arguments
              | Some _, Type_variable _ | None, _ -> [] in
            let fields = List.concat_map (fun ((constructor : Functional_ir.constructor), _, _) -> constructor.fields) group.constructors in
            expose (List.rev_append arguments (List.rev_append fields pending)) in
  List.iter (fun (constant, (destination : Layout.destination)) ->
      if destination.visibility = Layout.Public then blaming context constant (fun () -> expose [type_of constant])) lowering.values;
  List.iter (fun (group : Datatype_layout.group) ->
      if group.binding.destination.visibility = Layout.Public then within context group (fun () -> expose [group.ty])) datatype_groups
