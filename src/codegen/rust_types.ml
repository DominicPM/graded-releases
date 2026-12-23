[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Rust_ir

type t = {
  program : Rust_program.t;
  graph : Type_graph.t;
  actual_graph : Type_graph.t;
}

(* A shared representation depends on its native argument types too:
   Node (Wrapper Node) still needs indirection when Wrapper is generic. *)
let rec dependencies program source =
  let context = Rust_program.context program in
  Search_control.step (control context);
  match source with
  | Type_variable _ -> []
  (* A proposition is presented by the unit type. *)
  | _ when type_equal source prop_type -> []
  | _ when Option.is_some (carrier context source) -> dependencies program (Internal_error.expected "carrier" (carrier context source))
  (* A callable has its own reference-counted indirection, so it cannot
     create a direct representation cycle or implement Copy. *)
  | Type_application (symbol, [argument; result], _) when symbol_equal symbol Syntax.function_symbol ->
      ignore (dependencies program argument);
      ignore (dependencies program result);
      [source]
  | _ when Rust_program.viewed program source -> Rust_program.unsigned_problem program source
      "Rust unsigned views currently support scalar identity boundaries; datatype fields need an explicit boundary implementation"
  (* An external quotient has no generated datatype node. Retain it as an
     unknown leaf so its containing types do not acquire a Copy claim. *)
  | _ when opaque_quotient context source || native_natural context source || Option.is_some (codata context source)
           || Option.is_some (native_codata context source) -> [source]
  | Type_application _ -> let group = Rust_program.representation program source in
      (* A native deque owns its elements behind allocation, so its type
         arguments do not create direct representation cycles. *)
      group.ty :: (match group.binding.representation, group.binding.scheme, source with
        | Some (Native_list _ | Native_array _), _, _ -> []
        | (Some (Variant | Record _ | Tuple | Native_boolean _ | Native_option _) | None), Some _, Type_application (_, arguments, _) ->
            List.concat_map (dependencies program) arguments
        | (Some (Variant | Record _ | Tuple | Native_boolean _ | Native_option _) | None), (Some _ | None),
          (Type_application _ | Type_variable _) -> [])

let create program =
  let context = Rust_program.context program in
  let control = control context and input = input context in
  let datatype_groups = Datatype_layout.groups (datatype_layout context) in
  let dependencies = dependencies program in
  let graph = Type_graph.build ~control (List.map (fun (group : Datatype_layout.group) ->
      group.ty, within context group (fun () -> match group.binding.representation with
        (* A native deque holds its elements behind its own allocation and
           is never Copy: it depends only on itself, a cycle that keeps
           every type holding one from claiming Copy. *)
        | Some (Native_list _ | Native_array _) -> [group.ty]
        | Some (Variant | Record _ | Tuple | Native_boolean _ | Native_option _) | None ->
            List.concat_map (fun ((constructor : Functional_ir.constructor), _, _) ->
                List.concat_map dependencies constructor.fields) group.constructors)) datatype_groups) in
  List.iter (fun (group : Datatype_layout.group) -> within context group @@ fun () -> match group.binding.representation with
      | Some (Tuple | Native_option _) ->
          let fields = List.concat_map (fun ((constructor : Functional_ir.constructor), _, _) -> constructor.fields) group.constructors in
          if List.exists (fun field -> List.exists (fun dependency ->
              Type_graph.same_component graph ~parent:group.ty ~field:dependency) (dependencies field)) fields then
            raise (Refused [Problem.make ?primary:group.binding.layout_source Problem.FunctionalRepresentation
                "Rust tuple and option type aliases cannot participate in recursive representation cycles; select a variant or record layout"])
      | Some (Variant | Record _ | Native_boolean _ | Native_list _ | Native_array _) | None -> ()) datatype_groups;
  let actual_graph = Type_graph.build ~control (List.map (fun (datatype : Functional_ir.datatype) ->
      datatype.ty, List.concat_map (fun (constructor : Functional_ir.constructor) -> constructor.fields) datatype.constructors)
      input.source.datatypes) in
  {program; graph; actual_graph}

let graph types = types.graph
let dependencies types = dependencies types.program

let boxed types parent field =
  let group = Rust_program.representation types.program parent in
  let parent = group.ty in
  let deque = match group.binding.representation with
    | Some (Native_list _ | Native_array _) -> true
    | Some (Variant | Record _ | Tuple | Native_boolean _ | Native_option _) | None -> false in
  not deque && List.exists (fun field -> Type_graph.same_component types.graph ~parent ~field) (dependencies types field)

let copy types source =
  not (native_natural (Rust_program.context types.program) source)
  && (Rust_program.viewed types.program source || Type_graph.closed_acyclic types.actual_graph source)

let rec check_callable_views program source =
  Search_control.step (control (Rust_program.context program));
  if Rust_program.viewed program source then Rust_program.unsigned_problem program source
      "Rust unsigned views currently support scalar identity boundaries; callable fields need an explicit boundary implementation";
  match source with
  | Type_variable _ -> ()
  | Type_application (_, arguments, _) -> List.iter (check_callable_views program) arguments

let rec ty program source =
  let context = Rust_program.context program in
  let control = control context and input = input context in
  let ty = ty program and parameter = Rust_program.parameter program in
  Search_control.step control;
  match source with
  | Type_variable name -> Parameter (parameter name)
  | _ when type_equal source prop_type -> Tuple []
  | _ when Option.is_some (carrier context source) -> ty (Internal_error.expected "carrier" (carrier context source))
  | _ when is_function source ->
      check_callable_views program source;
      let arguments, result = function_type source in
      Callable (List.map ty arguments, ty result)
  | _ when Rust_program.viewed program source ->
      Named (Rust_word.rust_type (Internal_error.expected "Rust_program.unsigned_storage" (Rust_program.unsigned_storage program source)), [])
  | _ when native_natural context source ->
      let model = Internal_error.expected "natural" (natural context) in
      Named (Rust_program.natural_path model model.target_type, [])
  | _ when opaque_quotient context source ->
      let selected = Internal_error.expected "Mapping.representation" (Mapping.representation input.mappings source) in
      Named (Rust_program.representation_reference program selected selected.target, [])
  | _ when Option.is_some (codata context source) ->
      let view = Internal_error.expected "codata" (codata context source) in
      if Type_parameters.names ~control source <> [] then
        refuse Problem.FunctionalCodata "external codata currently requires a ground source instance";
      Named (Rust_program.codata_path program view (Codata_external.target_type view), [])
  | _ when Option.is_some (native_codata context source) ->
      let binding, arguments = Internal_error.expected "native_codata" (native_codata context source) in
      Named (Rust_program.qualified program binding.destination, List.map ty arguments)
  | Type_application _ -> let group = Rust_program.representation program source in
      (* A datatype presented natively is written as the native type
         itself, its fields instantiated at this instance. *)
      let fields () =
        let substitution = match group.binding.scheme, group.ty, source with
          | Some _, Type_application (_, parameters, _), Type_application (_, arguments, _) ->
              List.map2 (fun argument parameter -> argument, to_type_variable parameter) arguments parameters
          | (Some _ | None), (Type_application _ | Type_variable _), (Type_application _ | Type_variable _) -> [] in
        List.map (fun ((constructor : Functional_ir.constructor), _, _) ->
            List.map (substitute_types substitution) constructor.fields) group.constructors in
      let native = match group.binding.representation with
        | Some (Native_boolean _) -> Some (Named ("::core::primitive::bool", []))
        | Some (Native_option _) ->
            (match List.find_opt (fun fields -> fields <> []) (fields ()) with
             | Some [field] -> Some (Named ("::core::option::Option", [ty field]))
             | Some ([] | _ :: _ :: _) | None -> None)
        | Some (Native_list _) ->
            (match List.find_opt (fun fields -> List.length fields = 2) (fields ()) with
             | Some [element; _] -> Some (Named ("::std::collections::VecDeque", [ty element]))
             | Some ([] | [_] | _ :: _ :: _ :: _) | None -> None)
        | Some (Native_array _) ->
            (* A kernel type shape: the wrapped list's single type argument. *)
            (match[@warning "-4"] fields () with
             | [[Type_application (_, [element], _)]] -> Some (Named ("::std::vec::Vec", [ty element])) | _ -> None)
        | Some Tuple -> (match fields () with [fields] -> Some (Tuple (List.map ty fields)) | _ -> None)
        | Some (Variant | Record _) | None -> None in
      match native with
      | Some native -> native
      | None ->
          let arguments = match group.binding.scheme, source with
            | Some _, Type_application (_, arguments, _) -> List.map ty arguments
            | (Some _ | None), (Type_application _ | Type_variable _) ->
                List.map (fun name -> Parameter (parameter name)) (Type_parameters.names ~control source) in
          Named (Rust_program.qualified program group.binding.destination, arguments)

let boundary_type program source = match Mapping.representation (input (Rust_program.context program)).mappings source with
  | None -> ty program source
  | Some representation -> Named (Rust_program.representation_reference program representation representation.target, [])

let clone_kind program source = match Datatype_layout.find (datatype_layout (Rust_program.context program)) source with
  | Some {binding = {representation = Some (Native_array _); _}; _} -> Some "array"
  | Some {binding = {representation = Some (Native_list _); _}; _} -> Some "list"
  | Some {binding = {representation = Some (Record _); _}; _} -> Some "record"
  | Some {binding = {representation = Some Tuple; _}; _} -> Some "tuple"
  | Some {binding = {representation = Some (Native_option _); _}; _} -> Some "option"
  | Some {binding = {representation = Some (Native_boolean _); _}; _} -> None
  | Some {binding = {representation = Some Variant | None; _}; _} -> Some "datatype"
  | None -> None

let rec carries_array program seen source =
  clone_kind program source = Some "array" ||
  not (List.exists (type_equal source) seen) &&
  ((match source with
    | Type_application (_, arguments, _) -> List.exists (carries_array program (source :: seen)) arguments
    | Type_variable _ -> false) ||
   List.exists (fun (datatype : Functional_ir.datatype) -> type_equal datatype.ty source &&
       List.exists (fun (constructor : Functional_ir.constructor) ->
           List.exists (carries_array program (source :: seen)) constructor.fields) datatype.constructors)
     (input (Rust_program.context program)).source.datatypes)

let rec mapped_boundary program source =
  let context = Rust_program.context program in
  Search_control.step (control context);
  (match Mapping.representation (input context).mappings source with
   | Some {codecs = None; _} -> false
   | Some {codecs = Some _; _} | None -> Option.is_some (Mapping.representation_entry (input context).mappings source)) ||
  match source with
  | Type_variable _ -> false
  | Type_application (_, arguments, _) -> List.exists (mapped_boundary program) arguments
