[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Ocaml_ir

type t = {
  context : Native_lowering.t;
  templates : (constructor_template * int) Terms.t;
  lookup : term -> Datatype.t option;
}

let create context constructors =
  let input = input context in
  let lookup = Functional_ir.datatype_of_eliminator
      (Datatype.datatypes (Environment.create (Theory.environment input.source.theory))) in
  {context; templates = Ocaml_constructors.table constructors; lookup}

let eliminator eliminations = eliminations.lookup

let eliminated eliminations (head : Functional_ir.expression) (arguments : Functional_ir.expression list) =
  let context = eliminations.context in
  match head.node, List.rev arguments with
  | Global constant, scrutinee :: handlers when Option.is_none (Mapping.operation (input context).mappings constant) ->
      let handlers = List.rev handlers in
      (match eliminator eliminations constant with
       | Some datatype when List.compare_lengths datatype.constructors handlers = 0 ->
           if native_natural context scrutinee.ty then
             if Natural_lowering.naturals datatype then Some (handlers, scrutinee, None) else None
           else
             let instance = Option.bind (Datatype_layout.find (datatype_layout context) scrutinee.ty)
                 (fun (group : Datatype_layout.group) ->
                   List.find_opt (fun (datatype : Functional_ir.datatype) -> type_equal datatype.ty scrutinee.ty)
                     group.instances) in
             (match instance with
              | Some instance when List.compare_lengths instance.constructors handlers = 0
                                   && List.for_all (fun (constructor : Functional_ir.constructor) ->
                                       match Terms.find_opt constructor.constant eliminations.templates with
                                       | Some (Array_template, _) | None -> false
                                       | Some ((Named_template _ | Boolean_template _ | Record_template _ | Tuple_template
                                               | Option_template _ | List_template _), _) -> true)
                                     instance.constructors ->
                  Some (handlers, scrutinee, Some instance.constructors)
              | Some _ | None -> None)
       | Some _ | None -> None)
  | (Local _ | Global _ | Apply _ | Lambda _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _
    | Measure _ | Present _ | Construct _ | Erased _), _ -> None
