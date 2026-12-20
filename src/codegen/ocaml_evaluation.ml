[@@@warning "+4"]

open Graded
open Native_lowering
open Ocaml_ir

type lowering = {
  context : Native_lowering.t;
  runtime_order : Functional_program.definition list;
  conversions : bool;
  hooks : bool;
  ordered_arrays : bool;
  constructors : (constructor_template * int) Terms.t;
  shared : Kernel.term -> Kernel.term;
  generated_arities : int Terms.t;
  values : Layout.destination Terms.t;
  qualified : Layout.destination -> string;
}

let array_constructor lowering constant = match Terms.find_opt constant lowering.constructors with
  | Some (Array_template, _) -> true
  | Some ((Named_template _ | Boolean_template _ | Record_template _ | Tuple_template | Option_template _ | List_template _), _)
  | None -> false

(* A generated helper is order-free when evaluating it cannot reach native
   code the client supplies: it applies no callback, selected operation,
   conversion or observer, and calls only order-free helpers. Where
   arrays may be updated in place, it reads none through its entries
   either. Two such calls give the same values in either evaluation
   order, so their operands need no sequencing. A selected entry hook
   makes every generated helper call observable, including a pure value
   helper. *)
let order_free lowering =
  let control = control lowering.context and input = input lowering.context in
  let candidates = if lowering.conversions || lowering.hooks then [] else
      List.filter (fun (definition : Functional_program.definition) ->
          Option.is_none (Mapping.operation input.mappings definition.code.source)) lowering.runtime_order in
  let rec effectful free (expression : Functional_ir.expression) =
    match expression.node with
    | Local _ | Erased _ -> false
    | Global constant -> not (Terms.mem constant lowering.constructors || Terms.mem (lowering.shared constant) free)
    | Apply _ ->
        (* Only an application extends the spine, and only a global can head a pure one. *)
        let head, arguments = Functional_ir.applications expression in
        let pure = match Functional_ir.global head with
          | Some constant ->
              (match Terms.find_opt constant lowering.constructors with
               | Some (_, arity) -> List.length arguments <= arity
               | None ->
                   let constant = lowering.shared constant in
                   Terms.mem constant free &&
                   (match Terms.find_opt constant lowering.generated_arities with
                    | Some arity -> List.length arguments <= arity
                    | None -> false))
          | None -> false in
        not pure || List.exists (effectful free) arguments
    | Lambda (_, body) -> effectful free body
    | Let definition -> effectful free definition.bound || effectful free definition.within
    (* Where arrays may be updated in place, in Linear mode or within
       a root's call owning them, an array read gives what the latest
       update left: it stays ordered with the updates, as the
       ownership analysis assumes. *)
    | Match matching when lowering.ordered_arrays && List.exists (fun (branch : Functional_ir.branch) ->
        array_constructor lowering branch.constructor) matching.branches -> true
    | Match matching -> effectful free matching.scrutinee ||
        List.exists (fun (branch : Functional_ir.branch) -> effectful free branch.body) matching.branches
    | Operation _ | Represent _ | Restrict _ | Observe _ | Measure _ | Present _ | Construct _ -> true in
  let rec settle free =
    Search_control.step control;
    let kept = Terms.filter (fun _ (code : Functional_ir.t) -> not (effectful free code.body)) free in
    if Terms.cardinal kept = Terms.cardinal free then free else settle kept in
  let free = settle (List.fold_left (fun found (definition : Functional_program.definition) ->
      Terms.add definition.code.source definition.code found) Terms.empty candidates) in
  Terms.fold (fun constant _ names ->
      match Terms.find_opt constant lowering.values, Terms.find_opt constant lowering.generated_arities with
      | Some destination, Some arity -> Native_names.add (lowering.qualified destination) arity names
      | _ -> names) free Native_names.empty

(* A work hook is charged on entry to a recursive definition and once
   for each entry an array traversal visits; every loop passes through
   one of them, so each iteration costs a constant charge. The constants
   whose evaluation can reach a charge are those calling a recursive
   definition, using an array or calling another such constant. *)
let hooked lowering =
  let control = control lowering.context and input = input lowering.context in
  if not lowering.hooks then Terms.empty else
  let rec reaches found (expression : Functional_ir.expression) =
    Search_control.step control;
    (match expression.node with
     | Global constant -> Terms.mem constant found || Terms.mem (lowering.shared constant) found || array_constructor lowering constant
     | Operation (operation, _) -> Option.is_some (Functional_operation.array operation)
     | Match matching -> List.exists (fun (branch : Functional_ir.branch) -> array_constructor lowering branch.constructor)
                           matching.branches
     | Local _ | Apply _ | Lambda _ | Represent _ | Restrict _ | Let _ | Observe _ | Measure _ | Present _ | Construct _
     | Erased _ -> false) || List.exists (reaches found) (Functional_ir.children expression) in
  let rec settle found =
    let grown = List.fold_left (fun found (definition : Functional_program.definition) ->
        let source = definition.code.source in
        (* A mapped operation runs external code, not its source body. *)
        if Terms.mem source found || Option.is_some (Mapping.operation input.mappings source) then found
        else if Option.is_some definition.recursion || Option.is_some definition.corecursion
                || reaches found definition.code.body then Terms.add source () found
        else found) found lowering.runtime_order in
    if Terms.cardinal grown = Terms.cardinal found then found else settle grown in
  settle Terms.empty
