[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Ocaml_ir

module Types = Map.Make (struct type t = simple_type let compare = type_compare end)

type t = {
  program : Ocaml_program.t;
  views : Ocaml_views.t;
  natural : Natural_model.t option;
  variables : (string, string) Hashtbl.t;
}

let create program views ~natural = {program; views; natural; variables = Hashtbl.create 8}

let context types = Ocaml_program.context types.program
let control types = control (context types)

let variable_scope types = Hashtbl.clear types.variables

let variable types name = match Hashtbl.find_opt types.variables name with
  | Some name -> name
  | None ->
      let index = Hashtbl.length types.variables in
      let actual = if index < 26 then String.make 1 (Char.chr (Char.code 'a' + index)) else "a" ^ string_of_int index in
      Hashtbl.add types.variables name actual;
      actual

let representation types source = match Datatype_layout.find (datatype_layout (context types)) source with
  | Some group -> group
  | None -> refuse Problem.FunctionalType
      ("functional type " ^ Symbol_reference.type_text source ^ " has no selected OCaml representation; schematic fields need generic dependencies or an explicit enclosing instance layout")

let access types (caller : Layout.destination) (target : Layout.destination) =
  Search_control.step (control types);
  let qualified = Ocaml_program.qualified types.program in
  if caller.file <> target.file && target.visibility <> Layout.Public then
    refuse Problem.FunctionalVisibility
      ("OCaml declaration " ^ qualified caller ^ " in " ^ caller.file ^
       " cannot reference private declaration " ^ qualified target ^ " in " ^ target.file ^
       "; place them in the same compilation unit or explicitly make the target public")

let function_symbol symbol = symbol_equal symbol Syntax.function_symbol

let check_types types caller sources =
  let context = context types in
  let seen = ref Types.empty in
  let rec check = function
    | [] -> ()
    | source :: pending when Types.mem source !seen -> check pending
    | source :: pending ->
        Search_control.step (control types);
        seen := Types.add source () !seen;
        match Ocaml_views.unsigned types.views source, carrier context source with
        | Some _, _ -> check pending
        | None, Some host -> check (host :: pending)
        | None, None ->
        match native_codata context source with
        | Some (_, arguments) -> check (arguments @ codata_fields context source @ pending)
        | None ->
        if type_equal source prop_type || opaque_quotient context source || native_natural context source
           || Option.is_some (codata context source)
        then check pending else match source with
        | Type_variable _ -> check pending
        | Type_application (symbol, children, _) when function_symbol symbol -> check (children @ pending)
        | Type_application (_, arguments, _) ->
            let group = representation types source in
            access types caller group.binding.destination;
            let arguments = match group.binding.scheme with Some _ -> arguments | None -> [] in
            check (arguments @ pending) in
  check sources

let rec ty types source =
  let context = context types in
  let input = input context and qualified = Ocaml_program.qualified types.program in
  let variables = Type_parameters.names ~control:(control types) in
  Search_control.step (control types);
  match Ocaml_views.unsigned types.views source, carrier context source with
  | Some binding, _ -> Unsigned binding.storage
  | None, Some host -> ty types host
  | None, None ->
  if type_equal source prop_type then External_type ["Stdlib"; "Unit"; "t"]
  else if native_natural context source then External_type (Internal_error.expected "types.natural" types.natural).target_type
  else if opaque_quotient context source then External_type (Internal_error.expected "Mapping.representation" (Mapping.representation input.mappings source)).target
  else match native_codata context source, codata context source with
  | Some (binding, arguments), _ -> Named (qualified binding.destination, List.map (ty types) arguments)
  | None, Some view ->
      if variables source <> [] then refuse Problem.FunctionalCodata "external codata currently requires a ground source instance";
      External_type (Ocaml_program.codata_path types.program view (Codata_external.target_type view))
  | None, None -> match source with
    | Type_variable name -> Variable (variable types name)
    | Type_application (symbol, [a; b], _) when function_symbol symbol -> Arrow (ty types a, ty types b)
    | Type_application (_, arguments, _) ->
        let group = representation types source in
        let parameters = match group.binding.scheme with
          | Some _ -> List.map (ty types) arguments
          | None -> variables source |> List.map (fun name -> Variable (variable types name)) in
        Named (qualified group.binding.destination, parameters)

let native_constructor types = function
  | Named_template name -> Named_constructor name
  | Boolean_template value -> Boolean_literal value
  | Tuple_template -> Tuple_constructor
  | Option_template present -> Option_constructor present
  | List_template cons -> List_constructor cons
  | Record_template (fields, source) -> Record_constructor (fields, ty types source)
  | Array_template -> refuse Problem.FunctionalConstructor "a native array is converted from its list, not constructed"

let rec boundary_type types source =
  Search_control.step (control types);
  match source with
  | Type_application (symbol, [argument; result], _) when function_symbol symbol ->
      Arrow (boundary_type types argument, boundary_type types result)
  | Type_application _ | Type_variable _ ->
      (match Mapping.representation (input (context types)).mappings source with
       | Some conversion -> External_type conversion.target
       | None -> ty types source)

(* A codec-free carrier is its own representation: nothing converts. *)
let convert select types source value = match Mapping.representation (input (context types)).mappings source with
  | Some {codecs = Some codecs; _} -> External_call (select codecs, [value])
  | Some {codecs = None; _} | None -> value

let converts types source = match Mapping.representation (input (context types)).mappings source with
  | Some {codecs = Some _; _} -> true
  | Some {codecs = None; _} | None -> false

let encode = convert (fun codecs -> codecs.Mapping.to_native)
let decode = convert (fun codecs -> codecs.Mapping.from_native)

let rec converted context source =
  Search_control.step (Native_lowering.control context);
  match Mapping.representation (Native_lowering.input context).mappings source with
  | Some ({codecs = Some _; _} as conversion) -> Some (source, conversion)
  | Some {codecs = None; _} | None -> match source with
    | Type_application (_, arguments, _) -> List.find_map (converted context) arguments
    | Type_variable _ -> None

let natural types = types.natural
