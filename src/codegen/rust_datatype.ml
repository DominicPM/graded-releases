[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Rust_ir

type lowering = {
  context : Native_lowering.t;
  unsigned : simple_type -> bool;
  runtime_group : Datatype_layout.group -> bool;
  graph : Type_graph.t;
  boxed : simple_type -> simple_type -> bool;
  parameter_scope : unit -> unit;
  parameter : string -> string;
  enter : Layout.destination -> unit;
  ty : simple_type -> ty;
  qualified : Layout.destination -> string;
}

let tuple (binding : Functional_native.datatype_binding) = match binding.representation, binding.constructors with
  | None, [_, name] -> String.equal name binding.destination.name
  | _ -> false

let declarations lowering =
  let context = lowering.context in
  let control = control context and input = input context in
  let datatype_layout = datatype_layout context in
  let datatype_groups = Datatype_layout.groups datatype_layout in
  (* The datatypes that can derive [Debug]: the greatest set none of whose
     fields mentions a callable, a datatype outside the set, or an external
     type other than a machine word or the natural runtime's type, which
     must implement it. *)
  let debug_groups =
    let rec printable groups source =
      Search_control.step control;
      not (is_function source) && match source with
      | Type_variable _ -> true
      | _ when lowering.unsigned source || native_natural context source -> true
      | _ when Option.is_some (carrier context source) -> printable groups (Internal_error.expected "carrier" (carrier context source))
      | _ when opaque_quotient context source || Option.is_some (codata context source)
             || Option.is_some (native_codata context source) -> false
      | Type_application (_, arguments, _) ->
          List.for_all (printable groups) arguments &&
          (match Datatype_layout.find datatype_layout source with
           | Some group -> List.memq group groups
           | None -> false) in
    let rec stable groups =
      let kept = List.filter (fun (group : Datatype_layout.group) ->
          List.for_all (fun ((constructor : Functional_ir.constructor), _, _) ->
              List.for_all (printable groups) constructor.fields) group.constructors) groups in
      if List.length kept = List.length groups then groups else stable kept in
    stable datatype_groups in
  let ordered_groups = Order_admission.agreeing ~control ~natural:(Option.is_some (natural context)) input datatype_layout in
  (* The datatypes whose values a recursive field holds through a link. A
     native option or tuple held so has the link module's own
     implementations instead. *)
  let linked_groups =
    let rec target source = match carrier context source with
      | Some carried -> target carried
      | None -> Datatype_layout.find datatype_layout source in
    List.concat_map (fun (group : Datatype_layout.group) -> within context group @@ fun () ->
        List.concat_map (fun ((constructor : Functional_ir.constructor), _, _) ->
            List.filter_map (fun field -> if not (lowering.boxed group.ty field) then None else
                match target field with
                | Some (found : Datatype_layout.group) -> (match found.binding.representation with
                    | Some (Tuple | Native_option _) -> None
                    | Some (Variant | Record _ | Native_boolean _ | Native_list _ | Native_array _) | None -> Some found)
                | None -> None) constructor.fields) group.constructors) datatype_groups in
  let projections = lazy (Source_normalisation.create ~control ~world:input.source.world
      ~contexts:input.source.contexts input.source.theory) in
  let datatypes = List.map (fun (group : Datatype_layout.group) -> within context group @@ fun () ->
      lowering.parameter_scope ();
      let binding = group.binding in
      lowering.enter binding.destination;
      let source_parameters = match binding.scheme, group.ty with
        | Some _, Type_application (_, arguments, _) -> List.map (function Type_variable name -> name
              | Type_application _ -> refuse Problem.FunctionalRepresentation "datatype declaration parameters must be type variables") arguments
        | Some _, Type_variable _ | None, _ -> Type_parameters.names ~control group.ty in
      let record = match binding.representation with
        | Some (Record fields) -> Some fields
        | Some (Variant | Tuple | Native_boolean _ | Native_option _ | Native_list _ | Native_array _) | None -> None in
      let variant = match binding.representation with
        | Some Variant | None -> true
        | Some (Record _ | Tuple | Native_boolean _ | Native_option _ | Native_list _ | Native_array _) -> false in
      let parameters = List.map lowering.parameter source_parameters in
      let actual = List.map (fun (datatype : Functional_ir.datatype) -> Array.of_list datatype.constructors) group.instances in
      {name = binding.destination.name; parameters; copy = Type_graph.closed_acyclic lowering.graph group.ty;
       debug = List.memq group debug_groups; ordered = List.memq group ordered_groups; equated = false; tuple = tuple binding;
       alias = (match binding.representation with
         | Some (Native_boolean _) -> Some Bool_alias
         | Some Tuple -> Some Tuple_alias
         | Some (Native_option _) -> Some Option_alias
         | Some (Native_list _) -> Some Deque_alias
         | Some (Native_array _) -> Some Vec_alias
         | Some (Variant | Record _) | None -> None);
       record_fields = record;
       selectors = (match record, group.instances with
         | Some fields, _ -> List.map (fun (field : Functional_native.datatype_field) -> field.name) fields
         | None, {Functional_ir.constructors = [first]; _} :: _
           when variant && List.exists is_function first.fields ->
             (match Source_normalisation.constructor_projections (Lazy.force projections) first.constant with
              | Ok (Some selected) -> List.map (fun (selector, _) -> Layout.basename selector) selected
              | Ok None | Error _ -> [])
         | None, _ -> []);
       lazy_layer = None;
       field_documentation = (match record with
         | Some fields -> List.map (Functional_native.field_documentation ~control input binding) fields
         | None -> []);
       constructors = List.mapi (fun index ((constructor : Functional_ir.constructor), name, doc) ->
           let instances = List.map (fun constructors -> (Array.get constructors index).Functional_ir.constant) actual in
           let first = Internal_error.head instances in
           begin_item context first;
           let result = name, List.map (fun field -> let actual = lowering.ty field in
               if lowering.boxed group.ty field then Boxed actual else actual) constructor.fields, doc in
           complete context first;
           List.iter (fun constant -> begin_item context constant; complete context constant) (Internal_error.tail instances);
           result) group.constructors;
       destination = binding.destination; documentation = binding.documentation; phantom = None;
       linked = List.memq group linked_groups}) datatype_groups in
  let datatypes = List.combine datatype_groups datatypes |> List.filter_map (fun (group, datatype) ->
      if lowering.runtime_group group then Some datatype else None) in
  (* A struct with a type parameter that no field uses, such as a value
     tagged by its format, marks the parameter with a PhantomData field,
     which constructions fill and patterns ignore. *)
  let datatypes = List.map (fun (datatype : datatype) ->
      let rec used found = function
        | Parameter name -> Names.add name found
        | Named (_, arguments) | Tuple arguments -> List.fold_left used found arguments
        | Boxed value | Shared value | Slice value -> used found value
        | Callable (arguments, result) | Opaque (arguments, result) -> List.fold_left used found (result :: arguments) in
      let found = List.fold_left (fun found (_, fields, _) -> List.fold_left used found fields) Names.empty datatype.constructors in
      match List.filter (fun name -> not (Names.mem name found)) datatype.parameters with
      | [] -> datatype
      | _ when Option.is_some datatype.alias -> datatype
      | unused ->
          let field = match datatype.record_fields with
            | Some fields ->
                let taken = List.map (fun (field : Functional_native.datatype_field) -> field.name) fields in
                let rec free index = let name = Layout.numbered "phantom" index in
                  if List.mem name taken then free (index + 1) else name in
                free 0
            | None when datatype.tuple -> ""
            | None -> refuse Problem.FunctionalRepresentation
                ("Rust enum " ^ datatype.name ^ " has a type parameter that no variant uses") in
          {datatype with phantom = Some (field, unused)}) datatypes in
  (* A codata type is a shared lazy cell of its layer, a struct with a
     field for each observation, an indexed one a callable of its indices. *)
  datatypes @ List.concat_map (fun (binding : Functional_native.codata_binding) ->
      lowering.parameter_scope ();
      lowering.enter binding.destination;
      let source_parameters = match binding.source with
        | Type_application (_, arguments, _) -> List.map (function Type_variable name -> name
              | Type_application _ -> refuse Problem.FunctionalRepresentation "codata declaration parameters must be type variables") arguments
        | Type_variable _ -> [] in
      let parameters = List.map lowering.parameter source_parameters in
      let observations = match Source_codata.declared input.source.theory binding.source with
        | Some declared -> declared.observations
        | None -> refuse Problem.FunctionalCodata "codata declaration is no longer registered" in
      let fields = List.map (fun (observation : Source_codata.observation) ->
          if observation.indices = [] then lowering.ty observation.result
          else Callable (List.map lowering.ty observation.indices, lowering.ty observation.result)) observations in
      let plain = {name = binding.destination.name; parameters; copy = false; debug = false; ordered = false; equated = false; tuple = false;
                   alias = None; record_fields = None; selectors = []; field_documentation = []; lazy_layer = None; constructors = [];
                   destination = binding.destination; documentation = binding.documentation; phantom = None;
                   linked = false} in
      let layer = Named (lowering.qualified binding.layer, List.map (fun name -> Parameter name) parameters) in
      let cell = match binding.cell with
        | Some cell -> cell.name
        | None -> refuse Problem.FunctionalCodata "codata declaration has no allocated Rust cell name" in
      [{plain with lazy_layer = Some (layer, cell)};
       {plain with name = binding.layer.name; destination = binding.layer; documentation = None;
                   record_fields = Some (List.map (fun name ->
                       {Functional_native.name; visibility = Layout.Public; projection = None}) binding.fields);
                   selectors = binding.fields;
                   field_documentation = List.map (fun _ -> None) binding.fields;
                   constructors = [binding.layer.name, fields, None]}]) input.codata
