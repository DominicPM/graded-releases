[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Rust_ir

type t = {
  context : Native_lowering.t;
  constructors : Rust_constructors.form Terms.t;
  selectors : (constant symbol * int) list;
  lookup : term -> Datatype.t option;
}

let create context constructors =
  let input = input context in
  let datatype_groups = Datatype_layout.groups (datatype_layout context) in
  (* The checked source selector of each record field, with the field's
     position: a call of one reads that field of its record. *)
  let selectors = List.concat_map (fun (group : Datatype_layout.group) ->
      match group.binding.representation with
      | Some (Record fields) -> List.concat (List.mapi (fun index (field : Functional_native.datatype_field) ->
          match Option.map (fun receipt -> (Source_normalisation.entry receipt).constant) field.projection with
          | Some (Constant (symbol, _)) -> [symbol, index]
          | Some (Variable _ | Application _ | Abstraction _) | None -> []) fields)
      | Some (Variant | Tuple | Native_boolean _ | Native_option _ | Native_list _ | Native_array _) | None -> [])
      datatype_groups in
  let lookup = Functional_ir.datatype_of_eliminator
      (Datatype.datatypes (Environment.create (Theory.environment input.source.theory))) in
  {context; constructors; selectors; lookup}

let selector_index eliminations = function
  | Constant (symbol, _) -> List.find_map (fun (selector, index) ->
      if symbol_equal selector symbol then Some index else None) eliminations.selectors
  | Variable _ | Application _ | Abstraction _ -> None

let eliminator eliminations = eliminations.lookup

let eliminated eliminations constant (arguments : Functional_ir.expression list) =
  match eliminator eliminations constant, List.rev arguments with
  | Some _, scrutinee :: handlers when not (native_natural eliminations.context scrutinee.ty) ->
      let handlers = List.rev handlers in
      let instance = Option.bind (Datatype_layout.find (datatype_layout eliminations.context) scrutinee.ty)
          (fun (group : Datatype_layout.group) ->
            List.find_opt (fun (datatype : Functional_ir.datatype) -> type_equal datatype.ty scrutinee.ty) group.instances) in
      (match instance with
       | Some datatype when List.compare_lengths datatype.constructors handlers = 0 ->
           let cases = List.map2 (fun (constructor : Functional_ir.constructor) handler ->
               match Terms.find_opt constructor.constant eliminations.constructors,
                     Functional_ir.opened (List.length constructor.fields) handler with
               | Some (_, Array_constructor, _, _), _ | None, _ | Some _, None -> None
               | Some (_, (Named_constructor _ | Boolean_literal _ | Record_constructor _ | Tuple_constructor
                          | Option_constructor _ | List_constructor _), _, _), Some (bindings, body) ->
                   Some (constructor.constant, bindings, body)) datatype.constructors handlers in
           if List.for_all Option.is_some cases then Some (scrutinee, List.map (Internal_error.expected "an entry of cases") cases) else None
       | Some _ | None -> None)
  | (Some _ | None), ([] | _ :: _) -> None

let natural_eliminated eliminations constant (arguments : Functional_ir.expression list) =
  match eliminator eliminations constant, arguments with
  | Some datatype, [if_zero; handler; scrutinee]
    when Natural_lowering.naturals datatype && native_natural eliminations.context scrutinee.ty ->
      (match Functional_ir.opened 1 handler with
       | Some ([field], if_successor) -> Some (scrutinee, if_zero, field, if_successor)
       | Some _ | None -> None)
  | (Some _ | None), _ -> None

let analysed eliminations (value : Functional_ir.expression) =
  let head, arguments = Functional_ir.applications value in
  match Functional_ir.global head with
  | Some constant when Option.is_none (Mapping.operation (input eliminations.context).mappings constant) ->
      (match eliminated eliminations constant arguments, natural_eliminated eliminations constant arguments with
       | Some (scrutinee, _), _ | None, Some (scrutinee, _, _, _) -> Some scrutinee
       | None, None -> None)
  | Some _ | None -> None

let rec same (first : Functional_ir.expression) (second : Functional_ir.expression) =
  match first.node with
  | Local first -> Option.fold ~none:false ~some:(fun (second : Functional_ir.binding) -> first.id = second.id)
                     (Functional_ir.local second)
  | Global first -> Option.fold ~none:false ~some:(term_equal first) (Functional_ir.global second)
  | Apply (function_1, argument_1) ->
      (match second.node with
       | Apply (function_2, argument_2) -> same function_1 function_2 && same argument_1 argument_2
       | Local _ | Global _ | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _
       | Measure _ | Present _ | Construct _ | Erased _ -> false)
  | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _ | Measure _ | Present _
  | Construct _ | Erased _ -> false

let rec plain (value : Functional_ir.expression) = match value.node with
  | Local _ | Global _ -> true
  | Apply (applied, argument) -> plain applied && plain argument
  | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _ | Measure _ | Present _
  | Construct _ | Erased _ -> false

let shareable eliminations (value : Functional_ir.expression) = match value.node with
  | Apply _ ->
      (match Functional_ir.global (fst (Functional_ir.applications value)) with
       | Some constant ->
           plain value && not (is_function value.ty) && not (Terms.mem constant eliminations.constructors)
           && Option.is_none (selector_index eliminations constant)
       | None -> false)
  | Local _ | Global _ | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _
  | Measure _ | Present _ | Construct _ | Erased _ -> false

let rec occurs part (value : Functional_ir.expression) =
  same part value || List.exists (occurs part) (Functional_ir.children value)
