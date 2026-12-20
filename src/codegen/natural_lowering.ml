[@@@warning "+4"]

let describe = function
  | Natural_operation.Literal digits -> Natural_model.Literal, 0, Some digits
  | Successor -> Successor, 1, None
  | Predecessor -> Predecessor, 1, None
  | Add -> Add, 2, None
  | Subtract -> Subtract, 2, None
  | Multiply -> Multiply, 2, None
  | Equal -> Equal, 2, None
  | Compare -> Compare, 2, None
  | Divide_remainder -> Divide_remainder, 2, None

let fits ~bound digits =
  let rec significant index =
    if index < String.length digits - 1 && digits.[index] = '0' then significant (index + 1) else index in
  let start = significant 0 in
  let digits = String.sub digits start (String.length digits - start) in
  String.length digits < String.length bound ||
  (String.length digits = String.length bound && String.compare digits bound <= 0)

(* The decimal digits of one more than [digits]. *)
let increment digits =
  let digits = Bytes.of_string digits in
  let rec carry index =
    if index < 0 then "1" ^ Bytes.to_string digits
    else if Bytes.get digits index = '9' then (Bytes.set digits index '0'; carry (index - 1))
    else (Bytes.set digits index (Char.chr (Char.code (Bytes.get digits index) + 1)); Bytes.to_string digits) in
  carry (Bytes.length digits - 1)

(* Only an operation can be a literal. *)
let[@warning "-4"] rec literal (value : Functional_ir.expression) = match value.node with
  | Operation (operation, operands) ->
      (match Functional_operation.kind operation, operands with
       | Natural (Natural_operation.Literal digits), [] -> Some digits
       | Natural Successor, [operand] -> Option.map increment (literal operand)
       | _ -> None)
  | _ -> None

let successor_literal kind operands =
  (* Only these operations fold on literals. *)
  match[@warning "-4"] kind, operands with
  | Natural_operation.Successor, [operand] -> Option.map increment (literal operand)
  | _ -> None

(* The constructor [Suc]. *)
let successor () =
  fst (Graded.Syntax.strip_applications (Graded.Syntax.make_successor Graded.Syntax.zero_term))

let branches (matching : Functional_ir.matching) =
  let find constant = List.find_opt (fun (branch : Functional_ir.branch) ->
      Graded.Kernel.term_equal branch.constructor constant) matching.branches in
  match List.length matching.branches, find Graded.Syntax.zero_term, find (successor ()) with
  | 2, Some zero, Some successor -> Some (zero, successor)
  | _ -> None

let naturals (datatype : Graded.Datatype.t) =
  match List.map (fun (constructor : Graded.Datatype.constructor) -> constructor.constant) datatype.constructors with
  | [zero; suc] -> Graded.Kernel.term_equal zero Graded.Syntax.zero_term && Graded.Kernel.term_equal suc (successor ())
  | _ -> false
