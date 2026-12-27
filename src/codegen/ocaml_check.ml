[@@@warning "+4"]

open Graded
open Ocaml_ir

let arity = function
  | Boolean_literal _ | List_constructor false | Option_constructor false -> Some 0
  | Option_constructor true -> Some 1
  | List_constructor true -> Some 2
  | Record_constructor (labels, _) -> Some (List.length labels)
  | Tuple_constructor | Named_constructor _ -> None

let literal text =
  let body = if String.length text > 1 && text.[0] = '-' then String.sub text 1 (String.length text - 1) else text in
  body <> "" && (match body.[0] with '0' .. '9' -> true | _ -> false)
  && String.for_all (function '0' .. '9' | 'a' .. 'z' | 'A' .. 'Z' | '_' -> true | _ -> false) body

(* The arities a name is declared with, among the program's datatypes. *)
let declared_arities units =
  let table = Hashtbl.create 64 in
  let rec datatypes = function
    | Ocaml_scope.Declaration (Datatypes group) -> List.iter (fun (datatype : datatype) ->
        List.iter (fun (name, fields, _) ->
            let found = Option.value ~default:[] (Hashtbl.find_opt table name) in
            Hashtbl.replace table name (List.length fields :: found)) datatype.constructors) group
    | Declaration (Definitions _) -> ()
    | Module (_, children) | Part (_, _, children) -> List.iter datatypes children in
  List.iter (fun unit -> List.iter datatypes unit.declarations) units;
  table

let faults units =
  let found = ref [] in
  let declared = declared_arities units in
  let fault where message = found := (where ^ ": " ^ message) :: !found in
  let expression where parameters body =
    let rec go scope value =
      let read name = if not (Names.mem name scope) then fault where ("local " ^ name ^ " is read where it is not bound") in
      let each = List.iter (go scope) in
      match value with
      | Local name -> read name
      | Unsigned_input (name, _) -> read name
      | Global _ | External_value _ | Decimal_string _ -> ()
      | Integer_literal text -> if not (literal text) then fault where ("malformed integer literal " ^ text)
      | Apply (a, b) | Conjoin (a, b) | Disjoin (a, b) | Equal (_, a, b) -> go scope a; go scope b
      | External_call (path, arguments) ->
          if path = [] then fault where "a call of an empty path";
          (match path, arguments with
           | ["Stdlib"; ("fst" | "snd" | "not" as name)], ([] | _ :: _ :: _) ->
               fault where ("Stdlib." ^ name ^ " is called with " ^ string_of_int (List.length arguments) ^ " operands")
           | _ -> ());
          each arguments
      | Lambda (name, body) -> go (Names.add name scope) body
      | Construct (form, fields) ->
          (match[@warning "-4"] arity form, form with
           | Some count, _ when count <> List.length fields ->
               fault where ("a constructor of arity " ^ string_of_int count ^ " is applied to " ^ string_of_int (List.length fields) ^ " operands")
           | None, Named_constructor name ->
               (match Hashtbl.find_opt declared name with
                | Some counts when not (List.mem (List.length fields) counts) ->
                    fault where ("constructor " ^ name ^ " is applied to " ^ string_of_int (List.length fields) ^ " operands")
                | Some _ | None -> ())
           | (Some _ | None), _ -> ());
          each fields
      | Let_tuple (names, bound, body) ->
          if names = [] then fault where "a tuple binding of no names";
          go scope bound; go (List.fold_left (fun scope name -> Names.add name scope) scope names) body
      | Project (value, _, _) | Force (value, _, _) | Delay value | Negate value -> go scope value
      | Conditional (condition, yes, no) -> go scope condition; go scope yes; go scope no
      | Word (_, operands) -> each operands
      | Match (scrutinee, branches) ->
          go scope scrutinee;
          List.iter (fun (form, fields, body) ->
              (match arity form with
               | Some count when count <> List.length fields ->
                   fault where ("a branch binds " ^ string_of_int (List.length fields) ^ " names for a constructor of arity " ^ string_of_int count)
               | Some _ | None -> ());
              go (List.fold_left (fun scope name -> Names.add name scope) scope fields) body) branches in
    go (Names.of_list parameters) body in
  let datatype (datatype : datatype) =
    let where = "datatype " ^ datatype.name in
    let fields = List.map (fun (_, fields, _) -> List.length fields) datatype.constructors in
    match datatype.form with
    | Variant | Boolean_alias | Array_alias _ | Lazy_alias _ -> ()
    | List_alias -> if not (List.mem 2 fields) then fault where "a list alias has no constructor of two fields"
    | Tuple_alias -> if List.length fields <> 1 then fault where "a tuple alias has not exactly one constructor"
    | Option_alias -> if not (List.exists (fun count -> count = 1) fields) then fault where "an option alias has no constructor of one field"
    | Record_type labels ->
        if List.length fields <> 1 then fault where "a record type has not exactly one constructor"
        else if List.exists (fun count -> count <> List.length labels) fields then fault where "a record type's labels and fields differ in number" in
  let rec nodes = function
    | Ocaml_scope.Declaration (Datatypes group) -> List.iter datatype group
    | Declaration (Definitions group) -> List.iter (fun (definition : definition) ->
        expression ("definition " ^ definition.destination.name) definition.parameters definition.body) group
    | Module (_, children) | Part (_, _, children) -> List.iter nodes children in
  List.iter (fun unit -> List.iter nodes unit.declarations) units;
  List.rev !found

let require (program : program) = match faults program.units with
  | [] -> ()
  | faults -> Internal_error.violated ("the OCaml intermediate form is malformed: " ^ String.concat "; " faults)
