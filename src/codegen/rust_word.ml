[@@@warning "+4"]

type narrowing = Word_expression.narrowing = Exact | Mask
type unary = Word_expression.unary = Complement | Negate_modulo
type binary = Word_expression.binary = Add_modulo | Subtract_modulo | Multiply_modulo | Bit_and | Bit_or | Bit_xor
  | Divide_zero_is_zero | Remainder_zero_is_dividend
  | Shift_left_zero_if_large | Shift_right_zero_if_large
type comparison = Word_expression.comparison = Equal | Less | Less_equal
include Word_expression.Make (struct
    let name = "Rust"
    let backend = "rust"
    let codes = {Word_expression.backend = Problem.RustWordBackend; storage = RustWordStorage; width = RustWordWidth;
                 narrowing = RustWordNarrowing; operand = RustWordOperand; input = RustWordInput;
                 literal = RustWordLiteral; expression_limit = RustWordExpressionLimit}
    let container ~storage_bits =
      if not (List.mem storage_bits [8; 16; 32; 64]) then Some "Rust unsigned storage requires 8, 16, 32 or 64 bits"
      else None
    let plan ~logical_bits:_ ~storage_bits:_ ~narrowing:_ = None
    let identifier name = Rust_backend.policy.identifier name && not (List.mem name Rust_backend.reserved)
  end)
let primitive_suffix storage = "u" ^ string_of_int (storage_bits storage)
let rust_type storage = "::core::primitive::" ^ primitive_suffix storage
let capabilities storage =
  ["rust.unsigned." ^ primitive_suffix storage;
   (match narrowing storage with Exact -> "rust.unsigned.exact" | Mask -> "rust.unsigned.mask")]
let unsigned_literal storage value = Printf.sprintf "%Lu%s" value (primitive_suffix storage)
(* Rendered fragments carry their Rust precedence: 100 for paths, literals,
   calls and method calls; 90 for prefix operators; 50 for shifts; 40, 30 and
   20 for [&], [^] and [|]; 10 for comparisons; 0 for block-like expressions,
   which are parenthesized wherever an operator or method follows them. *)
type ranked = {level : int; operator : string; text : string}
let atom text = {level = 100; operator = ""; text}
let parenthesize minimum value = if value.level >= minimum then value.text else "(" ^ value.text ^ ")"
let receiver = parenthesize 100
(* An infix operand is bare only as an atom or prefix expression, or under the
   same associative operator, so mixed bitwise and shift expressions read
   unambiguously. *)
let infix operator level left right =
  let operand value = if value.level >= 90 || (value.level = level && value.operator = operator) then value.text
    else "(" ^ value.text ^ ")" in
  {level; operator; text = operand left ^ " " ^ operator ^ " " ^ operand right}
let simple value = value.level = 100 && value.text <> "" &&
  String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '.' | ':' -> true | _ -> false) value.text
let renderer operands =
  let operands = Array.of_list operands in
  let next = ref 0 in
  (* Bind a repeated non-path operand once, in evaluation order. *)
  let bind hint value body =
    if simple value then body value else begin
      let name = "__graded_word_" ^ hint ^ string_of_int !next in incr next;
      let inner = body (atom name) in
      {level = 0; operator = ""; text = "{ let " ^ name ^ " = " ^ value.text ^ "; " ^ inner.text ^ " }"}
    end in
  let rec expression value =
    let selected = expression_storage value in
    let literal number = atom (unsigned_literal selected number) in
    let normalize value = match narrowing selected with
      | Exact -> value
      | Mask -> infix "&" 40 value (literal (mask selected)) in
    let method_call value name arguments =
      atom (receiver value ^ "." ^ name ^ "(" ^ String.concat ", " (List.map (fun argument -> argument.text) arguments) ^ ")") in
    match view value with
    | Input name -> normalize (atom name)
    | Operand index ->
        if index >= Array.length operands then invalid_arg "unsigned operand slot has no rendered operand";
        let level, text = operands.(index) in {level; operator = ""; text}
    | Literal number -> literal number
    | Unary (Complement, value) ->
        let value = expression value in
        (match narrowing selected with
         | Exact -> {level = 90; operator = "!"; text = "!" ^ parenthesize 90 value}
         | Mask -> infix "^" 30 value (literal (mask selected)))
    | Unary (Negate_modulo, value) -> normalize (method_call (expression value) "wrapping_neg" [])
    | Binary (operation, left, right) ->
        let left = expression left in
        let right = expression right in
        let zero = literal 0L in
        match operation with
        | Add_modulo -> normalize (method_call left "wrapping_add" [right])
        | Subtract_modulo -> normalize (method_call left "wrapping_sub" [right])
        | Multiply_modulo -> normalize (method_call left "wrapping_mul" [right])
        | Bit_and -> infix "&" 40 left right
        | Bit_or -> infix "|" 20 left right
        | Bit_xor -> infix "^" 30 left right
        | Divide_zero_is_zero -> method_call (method_call left "checked_div" [right]) "unwrap_or" [zero]
        | Remainder_zero_is_dividend -> bind "dividend" left (fun left ->
            method_call (method_call left "checked_rem" [right]) "unwrap_or" [left])
        | Shift_left_zero_if_large | Shift_right_zero_if_large ->
            bind "value" left (fun left -> bind "count" right (fun count ->
                let shifted = if operation = Shift_left_zero_if_large
                  then normalize (infix "<<" 50 left count) else infix ">>" 50 left count in
                {level = 0; operator = ""; text = "if " ^ count.text ^ " >= " ^
                  unsigned_literal selected (Int64.of_int (logical_bits selected)) ^ " { " ^ zero.text ^
                  " } else { " ^ shifted.text ^ " }"})) in
  expression
let render_ranked ?(operands = []) value =
  let value = renderer operands value in value.level, value.text
let render ?operands value = snd (render_ranked ?operands value)
let render_predicate ?(operands = []) predicate =
  let expression = renderer operands in
  let operand value = parenthesize 90 (expression value) in
  let comparison, left, right = comparison predicate in
  operand left ^ (match comparison with
    | Equal -> " == " | Less -> " < " | Less_equal -> " <= ") ^ operand right
