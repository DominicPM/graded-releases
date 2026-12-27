[@@@warning "+4"]

open Graded
open Rust_ir

module Ids = Set.Make (Int)
module Paths = Map.Make (struct type t = string * string let compare = compare end)

type rule = Scope | Reference | Arity | Shape | Coverage | Move | Duplicate | Declaration | Literal
type item = Datatype of Layout.destination | Definition of Layout.destination
type fault = {item : item; rule : rule; message : string}

(* What the form determines of a value's type: enough to tell values that
   cannot be of one type apart. [Nominal] is the path of a generated type from
   the crate root. References and links have the shape of what they hold. *)
type shape = Unknown | Truth | Optional | Deque | Array | Product of int | Function of int | Nominal of string

(* [owned] holds of a value that is certainly not [Copy], which a use by value
   moves; it is false when that is not known. *)
type known = {shape : shape; owned : bool}

let unknown = {shape = Unknown; owned = false}
let read known = {known with owned = false}

let describe = function
  | Unknown -> "a value of unknown type"
  | Truth -> "a Boolean"
  | Optional -> "an option"
  | Deque -> "a deque"
  | Array -> "a vector"
  | Product 0 -> "the unit value"
  | Product count -> "a tuple of " ^ string_of_int count
  | Function arity -> "a callable of " ^ string_of_int arity ^ " arguments"
  | Nominal path -> "a " ^ path

let compatible first second = first = Unknown || second = Unknown || first = second

(* A binding in scope under its name. [hidden] is an outer local that the
   closure being checked does not capture, [fixed] one captured by a closure
   that may be called again, and [once] a callback called at most once. *)
type binding = {id : int; known : known; hidden : bool; fixed : bool; once : bool}

(* The generated items by file and path from the crate root, and the modules
   holding them. *)
type items = {datatypes : datatype Paths.t; functions : definition Paths.t; modules : unit Paths.t}

let absolute (destination : Layout.destination) = "crate::" ^ Layout.qualified ~separator:"::" destination

(* A path without its last component, and that component. *)
let split path = match String.rindex_opt path ':' with
  | Some index when index > 0 -> String.sub path 0 (index - 1), String.sub path (index + 1) (String.length path - index - 1)
  | _ -> "", path

let items datatypes definitions =
  let key (destination : Layout.destination) = destination.file, absolute destination in
  let modules found (destination : Layout.destination) =
    fst (List.fold_left (fun (found, path) name ->
        let path = path ^ "::" ^ name in Paths.add (destination.file, path) () found, path)
        (found, "crate") destination.modules) in
  let found = List.fold_left (fun found (datatype : datatype) -> modules found datatype.destination) Paths.empty datatypes in
  {datatypes = List.fold_left (fun found (datatype : datatype) -> Paths.add (key datatype.destination) datatype found)
       Paths.empty datatypes;
   functions = List.fold_left (fun found (definition : definition) -> Paths.add (key definition.destination) definition found)
       Paths.empty definitions;
   modules = List.fold_left (fun found (definition : definition) -> modules found definition.destination) found definitions}

(* The path of an item from the crate root, as named within [destination]. *)
let resolve (destination : Layout.destination) path = destination.file, absolute_path destination.modules path

(* Whether a path that names no generated item had to: it is relative to a
   generated module, or lies in one. An external item is named by an absolute
   path, or by one through a type of its own, such as [u64::from]. *)
let missing items destination path =
  not (String.starts_with ~prefix:"::" path) &&
  let file, resolved = resolve destination path in
  let parent, _ = split resolved in
  Paths.mem (file, parent) items.modules || parent = "crate" && not (String.starts_with ~prefix:"crate::" path)

(* What a type written within [destination] determines. [parameter] gives what
   its type parameters are. *)
let rec known items ~parameter destination ty =
  let known = known items ~parameter destination in
  let any types = List.exists (fun ty -> (known ty).owned) types in
  match ty with
  | Rust_ir.Parameter name -> parameter name
  | Tuple types -> {shape = Product (List.length types); owned = any types}
  | Boxed value -> {(known value) with owned = true}
  | Shared value -> read (known value)
  | Slice _ -> {shape = Array; owned = false}
  | Callable (arguments, _) | Opaque (arguments, _) -> {shape = Function (List.length arguments); owned = true}
  | Named ("::core::primitive::bool", []) -> {shape = Truth; owned = false}
  | Named (("::core::option::Option" | "::std::option::Option"), types) -> {shape = Optional; owned = any types}
  | Named ("::std::collections::VecDeque", _) -> {shape = Deque; owned = true}
  | Named ("::std::vec::Vec", _) -> {shape = Array; owned = true}
  | Named (path, _) -> nominal items (resolve destination path)
and nominal items key = match Paths.find_opt key items.datatypes with
  | None -> unknown
  | Some datatype -> match datatype.alias with
    | None -> {shape = Nominal (snd key); owned = not datatype.copy}
    | Some Bool_alias -> {shape = Truth; owned = false}
    | Some Option_alias -> {shape = Optional; owned = false}
    | Some Deque_alias -> {shape = Deque; owned = true}
    | Some Vec_alias -> {shape = Array; owned = true}
    | Some Tuple_alias -> match datatype.constructors with
      | [_, fields, _] -> {shape = Product (List.length fields); owned = false}
      | _ -> unknown

(* What a constructor builds, and the fields it takes where a generated
   declaration gives them. *)
type form =
  | Truth_form of bool
  | Optional_form of bool
  | Product_form
  | Variant_form of (string * string) * datatype * string * ty list

let form items destination (constructor : constructor_ref) =
  if constructor.tuple then Ok Product_form
  else match constructor.option, constructor.list, constructor.path with
    | Some present, _, _ -> Ok (Optional_form present)
    | None, Some _, _ -> Error "a deque constructor stands outside a deque's own construction and match"
    | None, None, "true" -> Ok (Truth_form true)
    | None, None, "false" -> Ok (Truth_form false)
    | None, None, "" -> Error "a vector constructor stands outside a conversion"
    | None, None, path ->
        let file, resolved = resolve destination path in
        let parent, name = split resolved in
        match Paths.find_opt (file, resolved) items.datatypes, Paths.find_opt (file, parent) items.datatypes with
        | Some ({constructors = [variant, fields, _]; alias = None; _} as datatype), _
          when datatype.tuple || Option.is_some datatype.record_fields ->
            Ok (Variant_form ((file, resolved), datatype, variant, fields))
        | _, Some ({alias = None; record_fields = None; tuple = false; _} as datatype) ->
            (match List.find_opt (fun (variant, _, _) -> String.equal variant name) datatype.constructors with
             | Some (_, fields, _) -> Ok (Variant_form ((file, parent), datatype, name, fields))
             | None -> Error ("the generated type " ^ parent ^ " has no constructor " ^ name))
        | _ -> Error ("no generated type has the constructor " ^ path)

let operands = function
  | Vector_get _ | Vector_push _ | Vector_make _ | Vector_scan _ -> 2
  | Vector_length _ -> 1
  | Vector_set _ | Vector_fold _ -> 3
  | Vector_modify _ -> 4

let count number noun = string_of_int number ^ " " ^ noun ^ if number = 1 then "" else "s"

let digits text = text <> "" && String.for_all (function '0' .. '9' -> true | _ -> false) text

(* Whether a closure's body uses a captured local whole, and so captures it
   whole, rather than reading only its fields. *)
let rec whole id = function
  | Local local | Callback local | Owned_callback local -> local.id = id
  | Project (Local _, _, _) | Observation (Local _, _, _) -> false
  | Invoke (local, arguments) -> local.id = id || List.exists (whole id) arguments
  | Closure closure ->
      List.exists (fun (_, value) -> whole id value) closure.initializers
      || not (List.exists (fun ((local : local), _) -> local.id = id) closure.initializers) && whole id closure.body
  | (Borrow _ | Dereference _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _
    | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _
    | Construct _ | List_cons _ | List_empty | List_match _ | Project _ | Observation _ | Call _ | Invoke_value _
    | Box _ | Shared_callable _ | Let _ | Match _ | Vector _) as value -> List.exists (whole id) (children value)

(* The faults of the types an item writes: each generated type at its number
   of arguments, and only type parameters the item declares. *)
let check_type ~fault items destination declared ty =
  List.iter (function
      | Rust_ir.Parameter name ->
          if not (List.mem name declared) then fault Scope ("the type parameter " ^ name ^ " is not declared")
      | Named (path, arguments) ->
          (match Paths.find_opt (resolve destination path) items.datatypes with
           | Some datatype ->
               let expected = List.length datatype.parameters and given = List.length arguments in
               if expected <> given then
                 fault Arity ("the type " ^ path ^ " takes " ^ count expected "argument" ^ " and is given " ^ string_of_int given)
           | None ->
               (* A type of a single name may be an external one. *)
               if String.contains path ':' && missing items destination path then
                 fault Reference ("the type " ^ path ^ " is not generated"))
      | Tuple _ | Boxed _ | Shared _ | Slice _ | Callable _ | Opaque _ -> ()) (types_in ty)

let repeated names =
  List.sort_uniq String.compare (List.filter (fun name ->
      List.length (List.filter (String.equal name) names) > 1) names)

let check_datatype ~fault items (datatype : datatype) =
  let fault_unless condition message = if not condition then fault Declaration message in
  let twice what names = List.iter (fun name -> fault Duplicate (what ^ " " ^ name ^ " is declared twice")) (repeated names) in
  let arities = List.map (fun (_, fields, _) -> List.length fields) datatype.constructors in
  let types = List.concat_map (fun (_, fields, _) -> fields) datatype.constructors
    @ Option.to_list (Option.map fst datatype.lazy_layer) in
  twice "the type parameter" datatype.parameters;
  twice "the constructor" (List.map (fun (name, _, _) -> name) datatype.constructors);
  List.iter (check_type ~fault items datatype.destination datatype.parameters) types;
  (match datatype.alias, datatype.record_fields with
   | Some Bool_alias, _ -> fault_unless (List.for_all (( = ) 0) arities) "a Boolean alias has a constructor with fields"
   | Some Tuple_alias, _ -> fault_unless (List.length arities = 1) "a tuple alias has not exactly one constructor"
   | Some Option_alias, _ ->
       fault_unless (List.sort compare arities = [0; 1]) "an option alias has not one constructor without fields and one of one field"
   | Some Deque_alias, _ ->
       fault_unless (List.sort compare arities = [0; 2]) "a deque alias has not one constructor without fields and one of two fields"
   | Some Vec_alias, _ ->
       fault_unless (match[@warning "-4"] datatype.constructors with [_, [Named (_, [_])], _] -> true | _ -> false)
         "a vector alias has not one constructor of one deque"
   | None, Some fields ->
       let names = List.map (fun (field : Functional_native.datatype_field) -> field.name) fields
         @ Option.to_list (Option.map fst datatype.phantom) in
       twice "the field" names;
       fault_unless (arities = [List.length fields]) "a record has not one constructor with a field for each of its names";
       fault_unless (List.compare_lengths datatype.field_documentation fields = 0)
         "a record has not a documentation entry for each of its fields"
   | None, None ->
       fault_unless (not datatype.tuple || List.length arities = 1) "a struct has not exactly one constructor");
  if datatype.copy then
    List.iter (fun ty -> if (known items ~parameter:(fun _ -> unknown) datatype.destination ty).owned then
        fault Declaration "a type deriving Copy has a field that is not Copy") types;
  if Option.is_none datatype.alias then begin
    let used = List.concat_map types_in types |> List.filter_map (function Rust_ir.Parameter name -> Some name | Named _ | Tuple _ | Boxed _ | Shared _ | Slice _ | Callable _ | Opaque _ -> None) in
    let marked = Option.fold ~none:[] ~some:snd datatype.phantom in
    List.iter (fun name -> if not (List.mem name used || List.mem name marked) then
        fault Declaration ("the type parameter " ^ name ^ " is used by no field")) datatype.parameters
  end

let check_definition ~control ~fault items (definition : definition) =
  let destination = definition.destination in
  let generics = List.map snd definition.generics in
  let callable name = List.find_opt (fun (callback : callable) -> String.equal callback.name name) definition.callables in
  let written = known items destination ~parameter:(fun name -> match callable name with
      | Some callback -> {shape = Function (List.length callback.arguments); owned = true}
      (* A generic item knows nothing of its type but that it may not be [Copy]. *)
      | None -> {shape = Unknown; owned = true}) in
  (* A type of another item: its type parameters are whatever its use makes them. *)
  let foreign ?(callables = []) owner = known items owner ~parameter:(fun name ->
      match List.find_opt (fun (callback : callable) -> String.equal callback.name name) callables with
      | Some callback -> {shape = Function (List.length callback.arguments); owned = false}
      | None -> unknown) in
  let check_type = check_type ~fault items destination (generics @ List.map (fun (callback : callable) -> callback.name) definition.callables) in
  let arity what expected given =
    if expected <> given then fault Arity (what ^ " takes " ^ count expected "operand" ^ " and is given " ^ string_of_int given) in
  let expect what shape found =
    if not (compatible shape found.shape) then
      fault Shape (what ^ " is " ^ describe found.shape ^ " where " ^ describe shape ^ " is needed") in
  let agree first second =
    if not (compatible first.shape second.shape) then
      fault Shape ("branches give both " ^ describe first.shape ^ " and " ^ describe second.shape);
    {shape = (if first.shape = Unknown then second.shape else first.shape); owned = first.owned || second.owned} in
  let moved = ref Ids.empty in
  (* Work done on each of several paths, after any one of which the
     evaluation goes on. *)
  let alternatives works =
    let before = !moved in
    let results = List.map (fun work -> moved := before; let result = work () in result, !moved) works in
    moved := List.fold_left (fun found (_, after) -> Ids.union found after) before results;
    List.map fst results in
  (* A local's scope opened around some work: a move of the local within it
     says nothing of another of the same identity outside, as when a closure's
     clone of a value takes that value's name. *)
  let within scope bindings work =
    let outside = !moved in
    let scope = List.fold_left (fun scope ((local : local), known) ->
        moved := Ids.remove local.id !moved;
        Calls.add local.name {id = local.id; known; hidden = false; fixed = false; once = false} scope) scope bindings in
    let result = work scope in
    List.iter (fun ((local : local), _) ->
        moved := if Ids.mem local.id outside then Ids.add local.id !moved else Ids.remove local.id !moved) bindings;
    result in
  let find scope (local : local) = match Calls.find_opt local.name scope with
    | Some binding when binding.id = local.id ->
        if binding.hidden then fault Scope ("a closure reads the local " ^ local.name ^ " without capturing it");
        Some binding
    | Some _ -> fault Scope ("the local " ^ local.name ^ " is read where another local has its name"); None
    | None -> fault Scope ("the local " ^ local.name ^ " is read where it is not bound"); None in
  (* A local read in place, and one used by value. *)
  let borrow scope (local : local) = match find scope local with
    | None -> unknown
    | Some binding ->
        if Ids.mem local.id !moved then fault Move ("the local " ^ local.name ^ " is used after it was moved");
        binding.known in
  let consume scope (local : local) =
    let known = borrow scope local in
    if known.owned && not (Ids.mem local.id !moved) then begin
      if (Calls.find local.name scope).fixed then
        fault Move ("the local " ^ local.name ^ " is moved out of a closure that may be called again");
      moved := Ids.add local.id !moved
    end;
    known in
  let linked ty (value : expression) = match[@warning "-4"] ty, value with
    | Boxed _, (Construct _ | Boolean _ | List_cons _ | List_empty) -> fault Shape "a recursive field is given a value without its link"
    | (Rust_ir.Parameter _ | Named _ | Tuple _ | Shared _ | Slice _ | Callable _ | Opaque _), Box _ ->
        fault Shape "a field that holds no link is given one"
    | _ -> () in
  let rec go scope value =
    Search_control.step control;
    let each = List.map (go scope) in
    let truth what value = expect what Truth (go scope value) in
    match value with
    | Local local | Callback local | Owned_callback local -> consume scope local
    | Borrow value | Dereference value -> read (place scope value)
    | Clone value ->
        let {shape; _} = place scope value in
        {shape; owned = (match shape with
             | Deque | Array -> true
             | Nominal path -> (nominal items (destination.file, path)).owned
             | Unknown | Truth | Optional | Product _ | Function _ -> false)}
    | Project _ | Observation _ -> place scope value
    | Reference "()" -> {shape = Product 0; owned = false}
    | Reference path ->
        (match Paths.find_opt (resolve destination path) items.functions with
         | Some named when named.constant -> foreign named.destination named.result
         | Some named -> {shape = Function (List.length named.parameters); owned = false}
         | None ->
             if missing items destination path then fault Reference ("the path " ^ path ^ " names no generated item");
             unknown)
    | Boolean _ -> {shape = Truth; owned = false}
    | Integer_literal text | Decimal_string text ->
        if not (digits text) then fault Literal ("the numeral " ^ text ^ " is not written in digits");
        unknown
    | Negate value -> truth "a negated value" value; {shape = Truth; owned = false}
    | Conjoin (first, second) | Disjoin (first, second) ->
        truth "a connective's operand" first;
        (* The second operand may not be evaluated. *)
        ignore (alternatives [(fun () -> truth "a connective's operand" second); Fun.id]);
        {shape = Truth; owned = false}
    | Equal (first, second) ->
        (* [==] borrows its operands. *)
        let first = place scope first in
        expect "a compared value" first.shape (place scope second);
        {shape = Truth; owned = false}
    | Conditional (condition, yes, no) ->
        truth "a condition" condition;
        join (alternatives [(fun () -> go scope yes); (fun () -> go scope no)])
    | Convert (path, _, value) ->
        let given = go scope value in
        (match path with
         | "::std::collections::VecDeque::from" -> expect "a value converted to a deque" Array given; {shape = Deque; owned = true}
         | "::std::vec::Vec::from" -> expect "a value converted to a vector" Deque given; {shape = Array; owned = true}
         | _ -> unknown)
    | Normalize_unsigned (_, value) -> ignore (go scope value); unknown
    | Word (word, values) ->
        let expected = Rust_word.operand_count word and given = List.length values in
        if given < expected then
          fault Arity ("a word expression takes " ^ count expected "operand" ^ " and is given " ^ string_of_int given);
        ignore (each values); unknown
    | Box value -> {(go scope value) with owned = true}
    | Shared_callable value -> {(go scope value) with owned = true}
    | Construct (constructor, arguments) -> construct scope constructor arguments
    | List_empty -> {shape = Deque; owned = true}
    | List_cons (head, tail, element, collection) ->
        let first = go scope head in
        within scope [element, first] (fun scope ->
            let rest = go scope tail in
            expect "the tail of a deque" Deque rest;
            within scope [collection, rest] (fun _ -> ()));
        {shape = Deque; owned = true}
    | List_match (list, collection, nil, head, tail, cons) ->
        let list = go scope list in
        expect "a value matched as a deque" Deque list;
        let list = {list with shape = Deque} in
        within scope [collection, list] (fun scope ->
            join (alternatives [(fun () -> go scope nil);
                                (fun () -> within scope [head, unknown; tail, list] (fun scope -> go scope cons))]))
    | Call (path, arguments) -> call scope path arguments
    | Invoke (local, arguments) ->
        (* Calling a callback that may be called once consumes it. *)
        let known = match Calls.find_opt local.name scope with
          | Some {id; once = true; _} when id = local.id -> consume scope local
          | _ -> borrow scope local in
        applied ("the callable " ^ local.name) known arguments;
        ignore (each arguments); unknown
    | Invoke_value (callee, arguments) ->
        applied "a computed callable" (place scope callee) arguments;
        ignore (each arguments); unknown
    | Closure closure -> abstraction scope closure
    | Let (local, value, body) -> let bound = go scope value in within scope [local, bound] (fun scope -> go scope body)
    | Match (scrutinee, branches) -> matching scope scrutinee branches
    | Vector (operation, values) ->
        let expected = operands operation and given = List.length values in
        if expected <> given then begin
          fault Arity ("a native array operation takes " ^ count expected "operand" ^ " and is given " ^ string_of_int given);
          ignore (each values); unknown
        end else vector scope operation values
  and join = function [] -> unknown | first :: rest -> List.fold_left agree first rest
  and applied what known arguments = match known.shape with
    | Function expected -> arity what expected (List.length arguments)
    | Unknown -> ()
    | (Truth | Optional | Deque | Array | Product _ | Nominal _) as shape ->
        fault Shape (what ^ " is " ^ describe shape ^ " and cannot be called")
  (* A value read where it stands, a use that moves neither a local nor a
     field of one. *)
  and place scope value = match value with
    | Local local | Callback local | Owned_callback local -> borrow scope local
    | Dereference value -> read (place scope value)
    | Project (value, field, _) ->
        let base = place scope value in
        let lacks () = fault Shape (describe base.shape ^ " has no field " ^ field); unknown in
        let position = if digits field then int_of_string_opt field else None in
        (match base.shape, position with
         | Unknown, _ -> unknown
         | Product fields, Some index when index < fields -> unknown
         | Nominal path, _ ->
             (match Paths.find_opt (destination.file, path) items.datatypes with
              | Some ({constructors = [_, types, _]; record_fields = Some names; _} as datatype) ->
                  (match List.find_index (fun (name : Functional_native.datatype_field) -> name.name = field) names with
                   | Some index -> Option.fold ~none:unknown ~some:(fun ty -> read (foreign datatype.destination ty))
                       (List.nth_opt types index)
                   | None -> lacks ())
              | Some {constructors = [_, types, _]; tuple = true; _}
                when Option.fold ~none:false ~some:(fun index -> index < List.length types) position -> unknown
              | Some _ | None -> lacks ())
         | (Truth | Optional | Deque | Array | Product _ | Function _), _ -> lacks ())
    | Observation (value, field, cloned) ->
        let base = place scope value in
        let lacks () = fault Shape (describe base.shape ^ " has no observation " ^ field); unknown in
        (match base.shape with
         | Unknown -> unknown
         | Nominal path ->
             let layer = Option.bind (Paths.find_opt (destination.file, path) items.datatypes) (fun (codata : datatype) ->
                 match[@warning "-4"] codata.lazy_layer with
                 | Some (Named (layer, _), _) -> Paths.find_opt (resolve codata.destination layer) items.datatypes
                 | _ -> None) in
             (match layer with
              | Some ({constructors = [_, types, _]; record_fields = Some names; _} as layer) ->
                  (match List.find_index (fun (name : Functional_native.datatype_field) -> name.name = field) names with
                   | Some index -> Option.fold ~none:unknown ~some:(fun ty ->
                         let known = foreign layer.destination ty in if cloned then known else read known)
                       (List.nth_opt types index)
                   | None -> lacks ())
              | _ -> lacks ())
         | Truth | Optional | Deque | Array | Product _ | Function _ -> lacks ())
    | (Borrow _ | Reference _ | Boolean _ | Decimal_string _ | Integer_literal _ | Negate _ | Conjoin _
      | Disjoin _ | Equal _ | Conditional _ | Convert _ | Normalize_unsigned _ | Word _ | Clone _ | Construct _
      | List_cons _ | List_empty | List_match _ | Call _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _
      | Closure _ | Let _ | Match _ | Vector _) as value -> go scope value
  and construct scope constructor arguments =
    let given = List.map (fun argument -> go scope argument) arguments in
    match form items destination constructor with
    | Error message -> fault Reference message; unknown
    | Ok Product_form -> {shape = Product (List.length arguments); owned = List.exists (fun known -> known.owned) given}
    | Ok (Truth_form _) -> arity "a Boolean constructor" 0 (List.length arguments); {shape = Truth; owned = false}
    | Ok (Optional_form present) ->
        arity "an option's constructor" (Bool.to_int present) (List.length arguments);
        {shape = Optional; owned = List.exists (fun known -> known.owned) given}
    | Ok (Variant_form (key, datatype, name, fields)) ->
        fields_named constructor datatype name;
        arity ("the constructor " ^ name) (List.length fields) (List.length arguments);
        if List.compare_lengths fields arguments = 0 then
          List.iteri (fun index (field, (argument, known)) ->
              linked field argument;
              expect ("field " ^ string_of_int (index + 1) ^ " of " ^ name) (foreign datatype.destination field).shape known)
            (List.combine fields (List.combine arguments given));
        nominal items key
  (* A construction or pattern names the fields its declaration has, with its
     marker field. *)
  and fields_named (constructor : constructor_ref) (datatype : datatype) name =
    let declared = Option.map (List.map (fun (field : Functional_native.datatype_field) -> field.name)) datatype.record_fields in
    if constructor.fields <> declared || constructor.phantom <> Option.map fst datatype.phantom then
      fault Shape ("the constructor " ^ name ^ " is written with other fields than its declaration")
  and call scope path arguments =
    let given = List.map (fun argument -> go scope argument) arguments in
    let key = resolve destination path in
    let parent, name = split (snd key) in
    match Paths.find_opt key items.functions, Paths.find_opt (fst key, parent) items.datatypes with
    | Some callee, _ ->
        if callee.constant then fault Reference ("the constant " ^ path ^ " is called")
        else begin
          arity path (List.length callee.parameters) (List.length arguments);
          if List.compare_lengths callee.parameters arguments = 0 then
            List.iter2 (fun ((parameter : local), ty) known ->
                expect ("the argument " ^ parameter.name ^ " of " ^ path)
                  (foreign ~callables:callee.callables callee.destination ty).shape known) callee.parameters given
        end;
        foreign callee.destination callee.result
    | None, Some {lazy_layer = Some _; _} when name = "new" ->
        arity path 1 (List.length arguments);
        nominal items (fst key, parent)
    | None, _ ->
        if missing items destination path then fault Reference ("the path " ^ path ^ " names no generated function");
        unknown
  and abstraction scope closure =
    (* The clones and borrows bound before the closure, each under the name of
       the local it captures. *)
    let initialised = List.map (fun ((local : local), value) -> local, go scope value) closure.initializers in
    let initial (local : local) = List.find_opt (fun ((other : local), _) -> other.id = local.id) initialised in
    (* What the closure captures as it stands it takes whole when it uses it whole. *)
    List.iter (fun (local : local) -> if Option.is_none (initial local) then
        ignore (if whole local.id closure.body then consume scope local else borrow scope local)) closure.captures;
    let outer = Calls.map (fun binding -> {binding with hidden = true; fixed = false}) scope in
    let captured = List.fold_left (fun found (local : local) ->
        let binding = match initial local, Calls.find_opt local.name scope with
          | Some (_, known), _ -> {id = local.id; known; hidden = false; fixed = closure.repeatable; once = false}
          | None, Some binding -> {binding with hidden = false; fixed = closure.repeatable}
          | None, None -> {id = local.id; known = unknown; hidden = false; fixed = false; once = false} in
        Calls.add local.name binding found) outer closure.captures in
    let outside = !moved in
    moved := List.fold_left (fun moved (local : local) -> Ids.remove local.id moved) outside closure.captures;
    let result = within captured (List.map (fun (local, ty) -> check_type ty; local, written ty) closure.parameters)
        (fun scope -> go scope closure.body) in
    moved := outside;
    Option.iter (fun ty -> check_type ty; expect "a closure's result" (written ty).shape result) closure.result;
    {shape = Function (List.length closure.parameters); owned = false}
  and matching scope scrutinee branches =
    let scrutinised = place scope scrutinee in
    let forms = List.map (fun (constructor, _, _) -> form items destination constructor) branches in
    let expected = List.map2 (fun (constructor, (fields : local list), _) form ->
        let given = List.length fields in
        match form with
        | Error message -> fault Reference message; List.map (fun _ -> unknown) fields
        | Ok form ->
            let pattern what shape types =
              expect "a matched value" shape scrutinised;
              arity ("the pattern of " ^ what) (List.length types) given;
              if List.compare_lengths types fields = 0 then types else List.map (fun _ -> unknown) fields in
            match form with
            | Truth_form _ -> pattern "a Boolean" Truth []
            | Optional_form present -> pattern "an option" Optional (if present then [unknown] else [])
            | Product_form -> pattern "a tuple" (Product given) (List.map (fun _ -> unknown) fields)
            | Variant_form (key, datatype, name, types) ->
                fields_named constructor datatype name;
                if List.compare_lengths types fields = 0 then
                  List.iter2 (fun ty (field : local) ->
                      let link = match ty with Boxed _ -> true | Parameter _ | Named _ | Tuple _ | Shared _ | Slice _ | Callable _ | Opaque _ -> false in
                      if link <> field.boxed then
                        fault Shape ("the field " ^ field.name ^ " of " ^ name ^
                          if link then " is bound without its link" else " is bound as a link and holds none")) types fields;
                (* A field of a value matched by reference is a reference. *)
                pattern name (nominal items key).shape
                  (List.map (fun ty -> read (foreign datatype.destination ty)) types)) branches forms in
    coverage scrutinised forms;
    join (alternatives (List.map2 (fun (_, fields, body) known () ->
        within scope (List.combine fields known) (fun scope -> go scope body)) branches expected))
  (* The branches' constructors are those of one type, each once. *)
  and coverage scrutinised forms =
    let forms = List.filter_map Result.to_option forms in
    let names = List.map (function
        | Truth_form value -> string_of_bool value
        | Optional_form present -> if present then "Some" else "None"
        | Product_form -> "a tuple"
        | Variant_form (_, _, name, _) -> name) forms in
    let required = match forms with
      | Truth_form _ :: _ -> ["true"; "false"]
      | Optional_form _ :: _ -> ["None"; "Some"]
      | Product_form :: _ -> ["a tuple"]
      | Variant_form (_, datatype, _, _) :: _ -> List.map (fun (name, _, _) -> name) datatype.constructors
      | [] -> match scrutinised.shape with
        | Nominal path -> Option.fold ~none:[] ~some:(fun (datatype : datatype) ->
              List.map (fun (name, _, _) -> name) datatype.constructors)
            (Paths.find_opt (destination.file, path) items.datatypes)
        | Unknown | Truth | Optional | Deque | Array | Product _ | Function _ -> [] in
    let kind = function
      | Truth_form _ -> Truth | Optional_form _ -> Optional | Product_form -> Product 0
      | Variant_form ((_, path), _, _, _) -> Nominal path in
    (match List.sort_uniq compare (List.map kind forms) with
     | [] | [_] ->
         List.iter (fun name -> if not (List.mem name names) then fault Coverage ("a match omits " ^ name)) required
     | _ -> fault Shape "a match has constructors of different types");
    List.iter (fun name -> fault Coverage ("a match reaches " ^ name ^ " twice, the second never")) (repeated names)
  (* The operands in the order and scope they are written in. *)
  and vector scope operation values =
    let array = {shape = Array; owned = true} and index = unknown in
    let entries shape value = expect "the operand of a native scan or fold" shape (go scope value) in
    match operation, values with
    | Vector_get (_, local), [value; position] ->
        ignore (go scope position);
        within scope [local, index] (fun scope -> expect "an indexed value" Array (go scope value));
        {shape = Optional; owned = false}
    | Vector_length _, [value] -> expect "a measured value" Array (go scope value); unknown
    | Vector_fold _, [value; initial; combine] ->
        entries Array value;
        let initial = go scope initial in
        expect "a fold's callback" (Function 2) (go scope combine);
        initial
    | Vector_scan _, [value; test] ->
        entries Deque value;
        expect "a scan's test" (Function 1) (go scope test);
        {shape = Truth; owned = false}
    | Vector_make _, [length; entry] -> ignore (go scope entry); ignore (go scope length); array
    | Vector_push updated, [value; entry] ->
        expect "an extended value" Array (go scope value);
        within scope [updated, array] (fun scope -> ignore (go scope entry));
        array
    | Vector_set (_, updated, _, slot), [value; position; entry] ->
        expect "an updated value" Array (go scope value);
        within scope [updated, array] (fun scope ->
            ignore (go scope position);
            ignore (alternatives [(fun () -> within scope [slot, unknown] (fun scope -> ignore (go scope entry))); Fun.id]));
        array
    | Vector_modify (_, _, updated, slot, field), [value; position; absent; entry] ->
        expect "an updated value" Array (go scope value);
        within scope [updated, array] (fun scope ->
            ignore (go scope position);
            ignore (alternatives [
                (fun () -> expect "an update's value beyond the end" Array (go scope absent));
                (fun () -> within scope [slot, unknown; field, unknown] (fun scope -> ignore (go scope entry)))]));
        array
    | (Vector_get _ | Vector_length _ | Vector_fold _ | Vector_scan _ | Vector_make _ | Vector_push _ | Vector_set _
      | Vector_modify _), _ -> Internal_error.violated "a native array operation has its number of operands" in
  List.iter (fun (_, ty) -> check_type ty) definition.parameters;
  List.iter (fun (callback : callable) -> List.iter check_type (callback.result :: callback.arguments)) definition.callables;
  check_type definition.result;
  List.iter (fun name -> fault Duplicate ("the parameter " ^ name ^ " is declared twice"))
    (repeated (List.map (fun ((local : local), _) -> local.name) definition.parameters));
  List.iter (fun name -> fault Duplicate ("the type parameter " ^ name ^ " is declared twice"))
    (repeated (generics @ List.map (fun (callback : callable) -> callback.name) definition.callables));
  if definition.constant && definition.parameters <> [] then fault Arity "a constant has parameters";
  let scope = List.fold_left (fun scope ((local : local), ty) ->
      let once = match ty with
        | Rust_ir.Parameter name -> Option.fold ~none:false ~some:(fun (callback : callable) -> not callback.repeated) (callable name)
        | Named _ | Tuple _ | Boxed _ | Shared _ | Slice _ | Callable _ | Opaque _ -> false in
      Calls.add local.name {id = local.id; known = written ty; hidden = false; fixed = false; once} scope)
      Calls.empty definition.parameters in
  let rec converted scope = function
    | [] -> expect "the result" (written definition.result).shape (go scope definition.body)
    | (local, value) :: rest -> let bound = go scope value in within scope [local, bound] (fun scope -> converted scope rest) in
  converted scope definition.conversions

(* The items sharing a name in one of the two namespaces of a module. A struct
   whose fields have no names is also a function, its constructor. *)
let check_names ~fault aliases (datatypes : datatype list) (definitions : definition list) =
  let types = Hashtbl.create 64 and values = Hashtbl.create 64 in
  let declare table item (destination : Layout.destination) =
    let key = destination.file, absolute destination in
    if Hashtbl.mem table key then
      fault item Duplicate ("the name " ^ Layout.qualified ~separator:"::" destination ^ " is declared twice in " ^ destination.file)
    else Hashtbl.add table key () in
  List.iter (fun (datatype : datatype) ->
      let item = Datatype datatype.destination in
      declare types item datatype.destination;
      Option.iter (fun (_, cell) -> declare types item {datatype.destination with name = cell}) datatype.lazy_layer;
      if datatype.tuple || Option.is_some datatype.lazy_layer then declare values item datatype.destination) datatypes;
  List.iter (fun alias -> declare types (Datatype alias) alias) aliases;
  List.iter (fun (definition : definition) -> declare values (Definition definition.destination) definition.destination) definitions

let faults ~control ?(aliases = []) datatypes definitions =
  let found = ref [] in
  let fault item rule message = found := {item; rule; message} :: !found in
  let items = items datatypes definitions in
  check_names ~fault aliases datatypes definitions;
  List.iter (fun (datatype : datatype) ->
      Search_control.step control;
      check_datatype ~fault:(fault (Datatype datatype.destination)) items datatype) datatypes;
  List.iter (fun (definition : definition) ->
      check_definition ~control ~fault:(fault (Definition definition.destination)) items definition) definitions;
  List.rev !found

let problems ~control (program : program) =
  let input = program.source in
  let definition destination =
    let source = List.find_map (fun (binding : Layout.binding) ->
        if binding.destination = destination then Some binding.constant else None) input.values in
    let primary = Option.bind source (fun source ->
        List.find_map (fun (definition : Functional_program.definition) ->
            if Kernel.term_equal definition.code.source source then
              Option.map (fun document -> Documentation.span (Documentation.source document)) definition.symbol.documentation
            else None) input.source.order) in
    source, Option.map Symbol_reference.name source, primary in
  let datatype destination =
    let native = List.find_map (fun (binding : Functional_native.datatype_binding) ->
        if binding.destination = destination then Some (Symbol_reference.type_text binding.source, binding.layout_source) else None)
        input.datatypes in
    match native with
    | Some (source, primary) -> None, Some source, primary
    | None -> None, List.find_map (fun (binding : Functional_native.codata_binding) ->
        if binding.destination = destination || binding.layer = destination then Some (Symbol_reference.type_text binding.source)
        else None) input.codata, None in
  List.map (fun {item; message; _} ->
      let kind, destination, (constant, source, primary) = match item with
        | Datatype destination -> "type", destination, datatype destination
        | Definition destination -> "function", destination, definition destination in
      constant, Problem.make ?primary Problem.RustForm
        ("the generated Rust " ^ kind ^ " " ^ Layout.qualified ~separator:"::" destination ^ " in " ^ destination.file ^
         Option.fold ~none:"" ~some:(fun source -> ", for " ^ source ^ ",") source ^ " is malformed: " ^ message))
    (faults ~control ~aliases:(List.map (fun (destination, _, _) -> destination) program.field_aliases)
       program.datatypes program.definitions)
