[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Ocaml_ir

type t = {
  templates : (constructor_template * int) Terms.t;
  locations : Layout.destination Terms.t;
}

let check_fields (group : Datatype_layout.group) = match group.binding.representation with
  | Some (Record fields) ->
      let fail message = raise (Refused [Problem.make ?primary:group.binding.layout_source
          Problem.FunctionalRepresentation message]) in
      if fields = [] then fail "OCaml record layouts require at least one field";
      List.iter (fun (field : Functional_native.datatype_field) ->
          if field.visibility <> Layout.Public then fail "OCaml cannot express independent private or crate record fields";
          if not (Ocaml_backend.policy.identifier field.name) || List.mem field.name Ocaml_backend.reserved then
            fail ("invalid OCaml record field name " ^ field.name)) fields
  | Some (Variant | Tuple | Native_boolean _ | Native_option _ | Native_list _ | Native_array _) | None -> ()

let create program =
  let context = Ocaml_program.context program in
  let control = control context in
  let datatype_layout = datatype_layout context in
  let datatype_groups = Datatype_layout.groups datatype_layout in
  let qualified = Ocaml_program.qualified program in
  let native_options = List.exists (fun (group : Datatype_layout.group) -> match group.binding.representation with
      | Some (Native_option _) -> true
      | Some (Variant | Record _ | Tuple | Native_boolean _ | Native_list _ | Native_array _) | None -> false)
      datatype_groups in
  List.fold_left (fun found (group : Datatype_layout.group) ->
      check_fields group;
      (match group.binding.representation with
       | None | Some Variant ->
           within context group (fun () -> List.iter (fun (_, name, _) ->
               Ocaml_program.place program Constructors {group.binding.destination with name}) group.constructors);
           (* Native options are written with the unqualified [None] and [Some]. *)
           if native_options && List.exists (fun (_, name, _) -> name = "None" || name = "Some") group.constructors then
             refuse Problem.FunctionalName
               ("OCaml constructor None or Some of " ^ qualified group.binding.destination ^
                " would shadow the native option; rename the constructor")
       | Some (Record _ | Tuple | Native_boolean _ | Native_option _ | Native_list _ | Native_array _) -> ());
      List.fold_left (fun found (datatype : Functional_ir.datatype) ->
          List.fold_left2 (fun {templates; locations} (constructor : Functional_ir.constructor) (declaration, name, _) ->
              Search_control.step control;
              if List.length constructor.fields > 1024 then refuse Problem.FunctionalArity "native constructor exceeds 1024 fields";
              let destination = {group.binding.destination with name} in
              let is constructor = term_equal declaration.Functional_ir.constant constructor in
              let location, template = match group.binding.representation with
                | None | Some Variant -> destination, Named_template (qualified destination)
                | Some (Native_boolean polarity) -> group.binding.destination, Boolean_template (is polarity.true_constructor)
                | Some (Record fields) -> group.binding.destination,
                    Record_template (List.map (fun (field : Functional_native.datatype_field) -> field.name) fields, datatype.ty)
                | Some Tuple -> group.binding.destination, Tuple_template
                | Some (Native_option option) -> group.binding.destination, Option_template (is option.some_constructor)
                | Some (Native_list list) -> group.binding.destination, List_template (is list.cons_constructor)
                | Some (Native_array _) ->
                    (* The wrapped list converts to and from the array only
                       as the target's own list. *)
                    let wraps_list = match constructor.fields with
                      | [list] -> (match Datatype_layout.find datatype_layout list with
                          | Some {binding = {representation = Some (Native_list _); _}; _} -> true
                          | Some {binding = {representation = Some (Variant | Record _ | Tuple | Native_boolean _
                                                                  | Native_option _ | Native_array _) | None; _}; _}
                          | None -> false)
                      | [] | _ :: _ :: _ -> false in
                    if not wraps_list then
                      raise (Refused [Problem.make ?primary:group.binding.layout_source Problem.FunctionalRepresentation
                          "an OCaml native array needs the native list presentation of the list it wraps"]);
                    group.binding.destination, Array_template in
              {templates = Terms.add constructor.constant (template, List.length constructor.fields) templates;
               locations = Terms.add constructor.constant location locations})
            found datatype.constructors group.constructors) found group.instances)
    {templates = Terms.empty; locations = Terms.empty} datatype_groups

let table constructors = constructors.templates
let location constructors constant = Terms.find_opt constant constructors.locations
