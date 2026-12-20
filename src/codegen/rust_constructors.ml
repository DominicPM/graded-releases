[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Rust_ir

type form = Layout.destination * constructor_form * simple_type * simple_type list

type t = {
  program : Rust_program.t;
  table : form Terms.t;
  phantoms : (string * string list * string, string) Hashtbl.t;
}

let create program =
  let context = Rust_program.context program in
  let control = control context in
  let datatype_groups = Datatype_layout.groups (datatype_layout context) in
  let table = ref Terms.empty in
  List.iter (fun (group : Datatype_layout.group) ->
      let binding = group.binding in
      (match binding.representation with Some (Record fields) ->
          List.iter (fun (field : Functional_native.datatype_field) ->
              if not (Rust_program.valid field.name) then raise (Refused [Problem.make ?primary:binding.layout_source
                  Problem.FunctionalName ("invalid Rust record field name " ^ field.name)])) fields
       | Some (Variant | Tuple | Native_boolean _ | Native_option _ | Native_list _ | Native_array _) | None -> ());
      (match binding.representation with
       | None | Some Variant -> List.iter (fun (_, name, _) ->
           if not (Rust_program.valid name) then refuse Problem.FunctionalName ("invalid Rust variant name " ^ name)) group.constructors
       | Some (Record _ | Tuple | Native_boolean _ | Native_option _ | Native_list _ | Native_array _) -> ());
      List.iter (fun (datatype : Functional_ir.datatype) ->
          List.iter2 (fun (constructor : Functional_ir.constructor) (declaration, name, _) ->
              Search_control.step control;
              if List.length constructor.fields > 1024 then refuse Problem.FunctionalArity "native constructor exceeds 1024 fields";
              let variant = match binding.representation with
                | Some (Native_boolean polarity) ->
                    (* The group polarity has original declaration types;
                       each instance was checked against its actual symbols. *)
                    Boolean_literal (term_equal declaration.Functional_ir.constant polarity.true_constructor)
                | Some (Record fields) -> Record_constructor (fields, binding.layout_source)
                | Some Tuple -> Tuple_constructor
                | Some (Native_option option) -> Option_constructor (term_equal declaration.Functional_ir.constant option.some_constructor)
                | Some (Native_list list) -> List_constructor (term_equal declaration.Functional_ir.constant list.cons_constructor)
                | Some (Native_array _) ->
                    (* The wrapped list converts to and from a vector only
                       as the target's own deque. *)
                    (match constructor.fields with
                     | [list] when (match (Rust_program.representation program list).binding.representation with
                         | Some (Native_list _) -> true
                         | Some (Variant | Record _ | Tuple | Native_boolean _ | Native_option _ | Native_array _) | None -> false) ->
                         Array_constructor
                     | [] | _ :: _ -> raise (Refused [Problem.make ?primary:binding.layout_source Problem.FunctionalRepresentation
                         "a Rust native array needs the native list presentation of the list it wraps"]))
                | Some Variant | None -> Named_constructor (if Rust_datatype.tuple binding then None else Some name) in
              (* Indirection follows the declared fields, as in the emitted
                 declaration: in [maybe (maybe flag)] the instance field
                 [maybe flag] is the declared [α] and is not boxed. *)
              table := Terms.add constructor.constant (binding.destination, variant, datatype.ty, declaration.Functional_ir.fields) !table)
            datatype.constructors group.constructors) group.instances) datatype_groups;
  {program; table = !table; phantoms = Hashtbl.create 8}

let table forms = forms.table

let record_phantoms forms datatypes =
  List.iter (fun (datatype : datatype) -> Option.iter (fun (field, _) ->
      Hashtbl.replace forms.phantoms (datatype.destination.file, datatype.destination.modules, datatype.destination.name) field)
      datatype.phantom) datatypes

let path forms destination =
  let program = forms.program in
  let qualified = Rust_program.qualified program and path = Rust_program.path in
  function
  | Boolean_literal value -> {path = string_of_bool value; fields = None; tuple = false; list = None; option = None; phantom = None}
  | Named_constructor variant -> {path = qualified destination ^
      Option.fold ~none:"" ~some:(fun name -> "::" ^ name) variant; fields = None; tuple = false; list = None; option = None;
      phantom = if Option.is_none variant then Hashtbl.find_opt forms.phantoms (destination.file, destination.modules, destination.name) else None}
  | Tuple_constructor -> {path = qualified destination; fields = None; tuple = true; list = None; option = None; phantom = None}
  | Option_constructor present -> {path = (if present then "Some" else "None"); fields = None; tuple = false; list = None;
                                   option = Some present; phantom = None}
  | List_constructor cons -> {path = ""; fields = None; tuple = false; list = Some cons; option = None; phantom = None}
  | Array_constructor -> {path = ""; fields = None; tuple = false; list = None; option = None; phantom = None}
  | Record_constructor (fields, source) ->
      List.iter (fun (field : Functional_native.datatype_field) ->
          if field.visibility = Layout.Private && not (Rust_program.prefix destination.Layout.modules (Rust_program.current_modules program)) then
            raise (Refused [Problem.make ?primary:source Problem.FunctionalVisibility
                ("Rust declaration " ^ Option.fold ~none:"<current>" ~some:path (Rust_program.current_destination program) ^
                 " cannot construct or match private field " ^ path destination ^ "::" ^ field.name ^
                 "; place the caller in the record's module or a descendant, or explicitly widen the field")])) fields;
      {path = qualified destination; fields = Some (List.map (fun (field : Functional_native.datatype_field) -> field.name) fields); tuple = false; list = None;
       option = None; phantom = Hashtbl.find_opt forms.phantoms (destination.file, destination.modules, destination.name)}
