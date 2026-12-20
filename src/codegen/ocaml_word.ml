[@@@warning "+4"]

type narrowing = Word_expression.narrowing = Exact | Mask
type unary = Word_expression.unary = Complement | Negate_modulo
type binary = Word_expression.binary = Add_modulo | Subtract_modulo | Multiply_modulo | Bit_and | Bit_or | Bit_xor
  | Divide_zero_is_zero | Remainder_zero_is_dividend
  | Shift_left_zero_if_large | Shift_right_zero_if_large
type comparison = Word_expression.comparison = Equal | Less | Less_equal
include Word_expression.Make (struct
    let name = "OCaml"
    let backend = "ocaml"
    let codes = {Word_expression.backend = Problem.OcamlWordBackend; storage = OcamlWordStorage; width = OcamlWordWidth;
                 narrowing = OcamlWordNarrowing; operand = OcamlWordOperand; input = OcamlWordInput;
                 literal = OcamlWordLiteral; expression_limit = OcamlWordExpressionLimit}
    let container ~storage_bits =
      if storage_bits <> 32 && storage_bits <> 63 && storage_bits <> 64 then
        Some "OCaml unsigned storage requires 32 (Int32), 63 (int) or 64 (Int64) bits"
      else None
    let plan ~logical_bits ~storage_bits ~narrowing =
      if storage_bits = 63 && (narrowing = Exact || logical_bits > 62) then
        Some "OCaml int storage requires Mask and a logical width of at most 62 bits"
      else None
    let identifier name = Ocaml_backend.policy.identifier name && not (List.mem name Ocaml_backend.reserved)
  end)
(* Storage of 63 bits is OCaml's immediate [int]; masked logical widths of at
   most 62 bits keep every stored value nonnegative, so ordinary signed integer
   operators already observe unsigned order, quotients and remainders. *)
let immediate storage = storage_bits storage = 63
let module_path storage = ["Stdlib"; (match storage_bits storage with 32 -> "Int32" | 63 -> "Int" | _ -> "Int64")]
(* Standard-library paths spelt as a unit that declares none of their names would. *)
let standalone path = Target_path.render (Target_path.scope Ocaml ~declared:[]) path
let ocaml_type ?(spell = standalone) storage = spell (Target_path.path Type (module_path storage @ ["t"]))
let capabilities storage =
  [(if immediate storage then "ocaml.unsigned.int" else "ocaml.unsigned.int" ^ string_of_int (storage_bits storage));
   (match narrowing storage with Exact -> "ocaml.unsigned.exact" | Mask -> "ocaml.unsigned.mask")]
let unsigned_literal storage value = match storage_bits storage with
  | 63 -> Printf.sprintf "%Ld" value
  | 32 -> Printf.sprintf "0x%Lxl" value
  | _ -> Printf.sprintf "0x%LxL" value
let mask_literal storage =
  if immediate storage then Printf.sprintf "0x%Lx" (mask storage) else unsigned_literal storage (mask storage)
(* Rendered fragments carry their OCaml precedence: 100 for names, literals
   and parenthesized forms; 90 for applications; 85 for prefix negation; 80
   for shifts; 70 for [*], [/], [mod] and the bitwise operators; 60 for [+]
   and [-]; 40 for comparisons; 10 for [if] and [let]. *)
type ranked = {level : int; operator : string; text : string}
let atom text = {level = 100; operator = ""; text}
let parenthesize minimum value = if value.level >= minimum then value.text else "(" ^ value.text ^ ")"
let apply name arguments =
  {level = 90; operator = ""; text = String.concat " " (name :: List.map (parenthesize 100) arguments)}
(* An infix operand is bare only as an atom, application or negation, or as
   the left operand of the same operator, so mixed arithmetic and bitwise
   expressions read unambiguously. *)
let infix operator level left right =
  let operand ~left value = if value.level >= 85 || (left && value.level = level && value.operator = operator)
    then value.text else "(" ^ value.text ^ ")" in
  {level; operator; text = operand ~left:true left ^ " " ^ operator ^ " " ^ operand ~left:false right}
let simple value = value.level = 100 && value.text <> "" &&
  String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '.' | '\'' -> true | _ -> false) value.text
let renderer spell operands =
  let operands = Array.of_list operands in
  let next = ref 0 in
  (* Bind a repeated non-name operand once, in evaluation order. *)
  let bind hint value body =
    if simple value then body value else begin
      let name = "__graded_word_" ^ hint ^ string_of_int !next in incr next;
      let inner = body (atom name) in
      {level = 10; operator = ""; text = "let " ^ name ^ " = " ^ value.text ^ " in " ^ inner.text}
    end in
  let conditional condition yes no =
    {level = 10; operator = ""; text = "if " ^ condition ^ " then " ^ parenthesize 11 yes ^ " else " ^ parenthesize 10 no} in
  let rec expression value =
    let selected = expression_storage value in
    let native name = spell (Target_path.path Value (module_path selected @ [name])) in
    let literal number = atom (unsigned_literal selected number) in
    let width = if immediate selected then string_of_int (logical_bits selected)
      else string_of_int (logical_bits selected) ^ (if storage_bits selected = 32 then "l" else "L") in
    let normalize value = match narrowing selected with
      | Exact -> value
      | Mask when immediate selected -> infix "land" 70 value (atom (mask_literal selected))
      | Mask -> apply (native "logand") [value; atom (mask_literal selected)] in
    match view value with
    | Input name -> normalize (atom name)
    | Operand index ->
        if index >= Array.length operands then invalid_arg "unsigned operand slot has no rendered operand";
        let level, text = operands.(index) in {level; operator = ""; text}
    | Literal number -> literal number
    | Unary (operation, value) ->
        let value = expression value in
        if immediate selected then (match operation with
          | Complement -> infix "lxor" 70 value (atom (mask_literal selected))
          | Negate_modulo -> normalize {level = 85; operator = "-"; text = "- " ^ parenthesize 90 value})
        else (match operation, narrowing selected with
          | Complement, Exact -> apply (native "lognot") [value]
          | Complement, Mask -> apply (native "logxor") [value; atom (mask_literal selected)]
          | Negate_modulo, _ -> normalize (apply (native "neg") [value]))
    | Binary (operation, left, right) ->
        let left = expression left in
        let right = expression right in
        let zero = literal 0L in
        let is_zero value = if immediate selected then value.text ^ " = 0"
          else (apply (native "equal") [value; zero]).text in
        let at_least_width value = if immediate selected then value.text ^ " >= " ^ width
          else (apply (native "unsigned_compare") [value; atom width]).text ^ " >= 0" in
        let arithmetic operator name =
          normalize (if immediate selected then infix operator 60 left right else apply (native name) [left; right]) in
        let bitwise operator name =
          if immediate selected then infix operator 70 left right else apply (native name) [left; right] in
        match operation with
        | Add_modulo -> arithmetic "+" "add"
        | Subtract_modulo -> arithmetic "-" "sub"
        | Multiply_modulo -> normalize (if immediate selected then infix "*" 70 left right
            else apply (native "mul") [left; right])
        | Bit_and -> bitwise "land" "logand"
        | Bit_or -> bitwise "lor" "logor"
        | Bit_xor -> bitwise "lxor" "logxor"
        | Divide_zero_is_zero -> bind "divisor" right (fun right ->
            conditional (is_zero right) zero
              (if immediate selected then infix "/" 70 left right else apply (native "unsigned_div") [left; right]))
        | Remainder_zero_is_dividend -> bind "dividend" left (fun left -> bind "divisor" right (fun right ->
            conditional (is_zero right) left
              (if immediate selected then infix "mod" 70 left right else apply (native "unsigned_rem") [left; right])))
        | Shift_left_zero_if_large | Shift_right_zero_if_large ->
            bind "count" right (fun count ->
                (* Only a large left shift needs the zero guard. *)
                let shifted = match immediate selected, operation = Shift_left_zero_if_large with
                  | true, true -> normalize (infix "lsl" 80 left count)
                  | true, false -> infix "lsr" 80 left count
                  | false, true -> normalize (apply (native "shift_left") [left; apply (native "to_int") [count]])
                  | false, false -> apply (native "shift_right_logical") [left; apply (native "to_int") [count]] in
                conditional (at_least_width count) zero shifted) in
  expression
let render_ranked ?(spell = standalone) ?(operands = []) value =
  let value = renderer spell operands value in value.level, value.text
let render ?spell ?operands value = snd (render_ranked ?spell ?operands value)
let render_predicate ?(spell = standalone) ?(operands = []) predicate =
  let expression = renderer spell operands in
  let comparison, left, right = comparison predicate in
  let storage = expression_storage left in
  let left = expression left and right = expression right in
  let native name = spell (Target_path.path Value (module_path storage @ [name])) in
  if immediate storage then
    let operand value = parenthesize 85 value in
    operand left ^ (match comparison with Equal -> " = " | Less -> " < " | Less_equal -> " <= ") ^ operand right
  else match comparison with
    | Equal -> (apply (native "equal") [left; right]).text
    | Less -> (apply (native "unsigned_compare") [left; right]).text ^ " < 0"
    | Less_equal -> (apply (native "unsigned_compare") [left; right]).text ^ " <= 0"
