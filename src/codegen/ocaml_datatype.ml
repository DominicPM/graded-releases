[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Ocaml_ir

module Types = Map.Make (struct type t = simple_type let compare = type_compare end)

type lowering = {
  context : Native_lowering.t;
  runtime_group : Datatype_layout.group -> bool;
  variable_scope : unit -> unit;
  variable : string -> string;
  ty : simple_type -> ty;
  qualified : Layout.destination -> string;
}

let declarations lowering =
  let context = lowering.context in
  let control = control context and input = input context in
  let datatype_groups = Datatype_layout.groups (datatype_layout context) in
  let datatypes = List.map (fun (group : Datatype_layout.group) -> within context group @@ fun () ->
      lowering.variable_scope ();
      let parameters = match group.binding.scheme, group.ty with
        | Some _, Type_application (_, arguments, _) -> List.map (function Type_variable name -> lowering.variable name
              | Type_application _ -> refuse Problem.FunctionalRepresentation "datatype declaration parameters must be type variables") arguments
        | Some _, Type_variable _ | None, _ -> List.map lowering.variable (Type_parameters.names ~control group.ty) in
      let actual = List.map (fun (datatype : Functional_ir.datatype) -> Array.of_list datatype.constructors) group.instances in
      {name = group.binding.destination.name; parameters;
       form = (match group.binding.representation, group.ty with
           | Some (Native_boolean _), _ -> Boolean_alias
           | Some Tuple, _ -> Tuple_alias
           | Some (Native_option _), _ -> Option_alias
           | Some (Native_list _), _ -> List_alias
           | Some (Native_array _), Type_application (_, [element], _) -> Array_alias (lowering.ty element)
           | Some (Native_array _), (Type_application _ | Type_variable _) ->
               refuse Problem.FunctionalRepresentation "a native array type has one entry type"
           | Some (Record fields), _ -> Record_type (List.map (fun (field : Functional_native.datatype_field) ->
               field.name, Functional_native.field_documentation ~control input group.binding field) fields)
           | (Some Variant | None), _ -> Variant);
       constructors = List.mapi (fun index ((constructor : Functional_ir.constructor), name, doc) ->
           let instances = List.map (fun constructors -> (Array.get constructors index).Functional_ir.constant) actual in
           let first = Internal_error.head instances in
           begin_item context first;
           let result = name, List.map lowering.ty constructor.fields, doc in
           complete context first;
           List.iter (fun constant -> begin_item context constant; complete context constant) (Internal_error.tail instances);
           result) group.constructors;
       destination = group.binding.destination; documentation = group.binding.documentation}) datatype_groups in
  (* A codata type abbreviates its layer under [Lazy.t]; the layer is a
     record with a field for each observation, an indexed one a function. *)
  let codata_declarations = List.map (fun (binding : Functional_native.codata_binding) ->
      lowering.variable_scope ();
      let arguments = match binding.source with Type_application (_, arguments, _) -> arguments | Type_variable _ -> [] in
      let parameters = List.map (function Type_variable name -> lowering.variable name
          | Type_application _ -> refuse Problem.FunctionalRepresentation "codata declaration parameters must be type variables") arguments in
      let variables = List.map (fun name -> Variable name) parameters in
      let observations = match Source_codata.declared input.source.theory binding.source with
        | Some declared -> declared.observations
        | None -> refuse Problem.FunctionalCodata "codata declaration is no longer registered" in
      let fields = List.map (fun (observation : Source_codata.observation) ->
          List.fold_right (fun index result -> Arrow (lowering.ty index, result)) observation.indices (lowering.ty observation.result)) observations in
      let alias = {name = binding.destination.name; parameters; form = Lazy_alias (Named (lowering.qualified binding.layer, variables));
                   constructors = []; destination = binding.destination; documentation = binding.documentation} in
      let layer = {alias with name = binding.layer.name; destination = binding.layer; documentation = None;
                   form = Record_type (List.map (fun field -> field, None) binding.fields);
                   constructors = [binding.layer.name, fields, None]} in
      (binding.source, alias), (make_type_variable (lowering.qualified binding.layer), layer)) input.codata in
  let keyed = List.map2 (fun (group : Datatype_layout.group) datatype -> group.ty, datatype) datatype_groups datatypes
    @ List.concat_map (fun (alias, layer) -> [alias; layer]) codata_declarations in
  let type_names = List.fold_left (fun found (key, (datatype : datatype)) ->
      Native_names.add (lowering.qualified datatype.destination) key found) Native_names.empty keyed in
  let rec dependencies native =
    Search_control.step control;
    match native with
    | Variable _ | External_type _ | Unsigned _ -> []
    | Arrow (a, b) -> dependencies a @ dependencies b
    | Named (name, arguments) -> Native_names.find name type_names :: List.concat_map dependencies arguments in
  let graph = Type_graph.build ~control (List.map (fun (key, (datatype : datatype)) ->
      key, match datatype.form with
        | Lazy_alias layer -> dependencies layer
        | Array_alias element -> List.concat_map (fun _ -> dependencies element) datatype.constructors
        | List_alias -> List.concat_map (fun (_, fields, _) ->
            match fields with [element; _] -> dependencies element | _ -> []) datatype.constructors
        | Variant | Boolean_alias | Tuple_alias | Option_alias | Record_type _ ->
            List.concat_map (fun (_, fields, _) -> List.concat_map dependencies fields) datatype.constructors) keyed) in
  List.iter2 (fun (group : Datatype_layout.group) (datatype : datatype) ->
      if (match datatype.form with Tuple_alias | Option_alias -> true
          | Variant | Boolean_alias | List_alias | Array_alias _ | Record_type _ | Lazy_alias _ -> false) && List.exists (fun (_, fields, _) -> List.exists (fun field ->
          List.exists (fun dependency -> Type_graph.same_component graph ~parent:group.ty ~field:dependency)
            (dependencies field)) fields) datatype.constructors then
        raise (Refused [Problem.make ?primary:group.binding.layout_source Problem.FunctionalRepresentation
            "this OCaml backend does not serialize tuple or option aliases in recursive representation cycles; select a variant or record layout"])) datatype_groups datatypes;
  let declarations = List.fold_left (fun found (key, datatype) -> Types.add key datatype found) Types.empty keyed in
  let datatypes = List.map (List.map (fun source -> Types.find source declarations)) (Type_graph.dependency_order graph) in
  let runtime_type_names = List.fold_left (fun found (group : Datatype_layout.group) ->
      if lowering.runtime_group group then Native_names.add (lowering.qualified group.binding.destination) () found else found)
      Native_names.empty datatype_groups in
  let runtime_type_names = List.fold_left (fun found ((_, (alias : datatype)), (_, (layer : datatype))) ->
      Native_names.add (lowering.qualified alias.destination) () (Native_names.add (lowering.qualified layer.destination) () found))
      runtime_type_names codata_declarations in
  List.filter (fun group -> List.exists (fun (datatype : datatype) ->
      Native_names.mem (lowering.qualified datatype.destination) runtime_type_names) group) datatypes
