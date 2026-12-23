[@@@warning "+4"]

open Graded
open Rust_ir

type names = {
  field_aliases : (Layout.destination * string list * ty) list;
  field_names : (Layout.destination * (ty * ty) list) list;
  aliases : ((string * string list * ty) * string) list;
}

let name ~control ~reserved datatypes definitions =
  (* Only a closure writes types of its own; any other value writes its children's. *)
  let rec body value = match value with
    | Closure closure -> List.map snd closure.parameters @ body closure.body
    | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Reference _ | Boolean _
    | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _
    | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty
    | List_match _ | Project _ | Observation _ | Call _ | Invoke _ | Invoke_value _ | Box _
    | Shared_callable _ | Let _ | Match _ | Vector _) as value -> List.concat_map body (children value) in
  (* Every type each item writes, by its destination. *)
  let written = List.map (fun (datatype : datatype) -> datatype.destination,
      List.concat_map (fun (_, fields, _) -> fields) datatype.constructors @
      Option.to_list (Option.map fst datatype.lazy_layer)) datatypes @
    List.map (fun (definition : definition) -> definition.destination,
      definition.result :: List.map snd definition.parameters @
      List.concat_map (fun (callback : callable) -> callback.result :: callback.arguments) definition.callables @
      body definition.body @ List.concat_map (fun (_, value) -> body value) definition.conversions) definitions in
  (* The names a module already declares: its items and its children. *)
  let declared file modules = List.fold_left (fun found ((destination : Layout.destination), _) ->
      if destination.file <> file then found
      else if destination.modules = modules then Names.add destination.name found
      else match List.nth_opt destination.modules (List.length modules) with
        | Some child when List.filteri (fun index _ -> index < List.length modules) destination.modules = modules ->
            Names.add child found
        | _ -> found) (Names.of_list reserved) written in
  (* A new type name in a module, numbered past the names taken there. *)
  let taken = Hashtbl.create 16 in
  let fresh file modules base =
    let names = match Hashtbl.find_opt taken (file, modules) with Some names -> names | None -> declared file modules in
    let rec attempt index = Search_control.step control;
      let name = if index = 0 then base else base ^ string_of_int index in
      if Names.mem name names then attempt (index + 1) else name in
    let name = attempt 0 in
    Hashtbl.replace taken (file, modules) (Names.add name names);
    name in
  (* A callable field of a datatype whose fields are named is written by
     its field's name, generic over the datatype's parameters it uses,
     where a definition over that datatype writes it within a tuple, as a
     representation function does. Fields of one type share the first
     one's name. A path is compared from the crate root. *)
  let field_aliases, field_names =
    let owners = List.filter_map (fun (datatype : datatype) -> match datatype.constructors with
        | [(_, fields, _)] when List.length datatype.selectors = List.length fields ->
            let modules = datatype.destination.modules in
            let named = List.fold_left (fun named (selector, field) -> match field with
                | Callable ([_], Tuple []) -> named
                | Callable _ when not (List.mem_assoc (absolute_type modules field) named) ->
                    named @ [absolute_type modules field, (selector, field)]
                | Callable _ | Parameter _ | Named _ | Tuple _ | Boxed _ | Shared _ | Slice _ | Opaque _ -> named)
                [] (List.combine datatype.selectors fields) in
            if named = [] then None
            else Some (absolute_path modules datatype.destination.name, (datatype, named))
        | _ -> None) datatypes in
    let declarations = Hashtbl.create 16 and shared = Hashtbl.create 16 in
    (* Fields of two datatypes in one module, of the same name and the same
       type over the same parameters, share one alias. *)
    let alias (datatype : datatype) (selector, field) =
      let key = datatype.destination, selector in
      match Hashtbl.find_opt declarations key with
      | Some found -> found
      | None ->
          let destination = datatype.destination in
          let used = List.filter (fun name -> List.exists (( = ) (Parameter name)) (types_in field)) datatype.parameters in
          let sharing = destination.file, destination.modules, selector, used, field in
          let found = match Hashtbl.find_opt shared sharing with
            | Some found -> found
            | None ->
                let name = fresh destination.file destination.modules (Rust_backend.camel selector) in
                let found = ({destination with name}, used, field) in
                Hashtbl.replace shared sharing found;
                found in
          Hashtbl.replace declarations key found;
          found in
    let renamings = List.filter_map (fun (definition : definition) ->
        let modules = definition.destination.modules in
        let types = List.concat_map types_in (List.assoc definition.destination written) in
        let fields = List.concat_map (function
            | Named (name, arguments) ->
                (match List.assoc_opt (absolute_path modules name) owners with
                 | Some ((datatype : datatype), named) when List.length arguments = List.length datatype.parameters ->
                     let bindings = List.combine datatype.parameters arguments in
                     let absolute = List.map (fun (parameter, argument) -> parameter, absolute_type modules argument) bindings in
                     List.map (fun (field, written) -> substitute absolute field, (datatype, written, bindings)) named
                 | Some _ | None -> [])
            | Parameter _ | Tuple _ | Boxed _ | Shared _ | Slice _ | Callable _ | Opaque _ -> []) types in
        let components = List.concat_map (function Tuple components -> components
            | Parameter _ | Named _ | Boxed _ | Shared _ | Slice _ | Callable _ | Opaque _ -> []) types in
        let renamed = List.sort_uniq compare (List.filter_map (fun component ->
            Option.map (fun ((datatype : datatype), written, bindings) ->
                let (destination : Layout.destination), used, _ = alias datatype written in
                component, Named (absolute_path [] (String.concat "::" (destination.modules @ [destination.name])),
                  List.map (fun name -> List.assoc name bindings) used))
              (List.assoc_opt (absolute_type modules component) fields)) components) in
        if renamed = [] then None else Some (definition.destination, renamed)) definitions in
    List.sort_uniq compare (Hashtbl.fold (fun _ found all -> found :: all) declarations []), renamings in
  (* A deeply nested ground type is named once in each module that writes
     it, by its constructors' names: [Double<Double<Unit>>] is
     [DoubleDoubleUnit]. Its spelling is relative to that module. *)
  let aliases =
    let candidates = List.sort_uniq compare (List.concat_map (fun ((destination : Layout.destination), types) ->
        List.map (fun ty -> destination.file, destination.modules, ty)
          (List.filter aliased (List.concat_map types_in types))) written) in
    let rec spelled = function
      | Named (name, types) ->
          let base = match List.rev (String.split_on_char ':' name) with last :: _ -> last | [] -> name in
          base ^ String.concat "" (List.map spelled types)
      | Parameter _ | Tuple _ | Boxed _ | Shared _ | Slice _ | Callable _ | Opaque _ -> "" in
    List.map (fun ((file, modules, ty) as key) -> key, fresh file modules (spelled ty)) candidates in
  {field_aliases; field_names; aliases}
