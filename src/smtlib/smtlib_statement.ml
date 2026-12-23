(** SMT-LIB scripts as Graded statements; see smtlib_statement.mli. *)
module Generated = Smt_solve.Generated
module Elaboration = Smt_solve.Elaboration
module Script = Generated.Logic.SMT.SMTLIB.Elaboration.Script
module Responses = Generated.Logic.SMT.SMTLIB.Responses
module Table = Generated.Logic.SMT.Terms.Table
module Persistent_array = Generated.Persistent_array

type law = Less | Less_equal | Equal | Lift_true | Lift_false | Drop

let role = function
  | Less -> "less" | Less_equal -> "less_equal" | Equal -> "equal"
  | Lift_true -> "lift_true" | Lift_false -> "lift_false" | Drop -> "drop"

type fact = Law of law | Instance of law * string

type value_sort = Boolean | Integer | Real | Declared of int | BitVector of int

type symbol = { variable : string; name : string; arguments : value_sort list; result : value_sort }

type resizing = { operation : string; parameters : int list; operands : int list; width : int }

type statement = {
  sorts : (string * string) list;
  renamed : (string * string) list;
  symbols : symbol list;
  declaration : string;
  classical : bool;
  widths : int list;
  resizings : resizing list;
  facts : (fact list, string) result;
}

exception Refused of string

let outside part = raise (Refused (part ^ " is outside the translation"))

(* The names of a script's top-level commands, in order, past comments,
   string literals and quoted symbols. A command's name quoted in bars is the
   symbol it quotes: [|push|] is [push]. *)
let commands text =
  let length = String.length text in
  let delimiter = function
    | ' ' | '\t' | '\n' | '\r' | '(' | ')' | ';' | '"' | '|' -> true
    | _ -> false in
  let rec line_end i = if i < length && text.[i] <> '\n' then line_end (i + 1) else i in
  let rec string_end i =
    if i >= length then i
    else if text.[i] <> '"' then string_end (i + 1)
    else if i + 1 < length && text.[i + 1] = '"' then string_end (i + 2)
    else i + 1 in
  let quoted_end i = match String.index_from_opt text i '|' with
    | Some j -> j + 1
    | None -> length in
  let rec space_end i =
    if i < length && String.contains " \t\n\r" text.[i] then space_end (i + 1)
    else if i < length && text.[i] = ';' then space_end (line_end i)
    else i in
  let rec symbol_end i = if i < length && not (delimiter text.[i]) then symbol_end (i + 1) else i in
  let rec scan depth i names =
    if i >= length then List.rev names
    else match text.[i] with
      | ';' -> scan depth (line_end i) names
      | '"' -> scan depth (string_end (i + 1)) names
      | '|' -> scan depth (quoted_end (i + 1)) names
      | '(' when depth = 0 ->
          let start = space_end (i + 1) in
          if start < length && text.[start] = '|' then
            let stop = quoted_end (start + 1) in
            let closed = stop - 1 > start && text.[stop - 1] = '|' in
            let name = String.sub text (start + 1) (stop - start - (if closed then 2 else 1)) in
            scan 1 stop (name :: names)
          else
            let stop = symbol_end start in
            scan 1 stop (String.sub text start (stop - start) :: names)
      | '(' -> scan (depth + 1) (i + 1) names
      | ')' -> scan (max 0 (depth - 1)) (i + 1) names
      | _ -> scan depth (i + 1) names in
  scan 0 0 []

let incremental = ["check-sat-assuming"; "push"; "pop"; "reset"; "reset-assertions"]

let require_single_query text =
  let names = commands text in
  let check_sats = List.length (List.filter (String.equal "check-sat") names) in
  if check_sats <> 1 || List.exists (fun name -> List.mem name incremental) names then
    raise (Refused "incremental script")

(* The type variables, lowercase Greek letters other than λ and ο, which
   looks like Latin o, with a subscript once they run out: the names
   Notation.type_variable gives, which this library cannot link. *)
let letters = ["α"; "β"; "γ"; "δ"; "ε"; "ζ"; "η"; "θ"; "ι"; "κ"; "μ"; "ν"; "ξ"; "π"; "ρ";
               "σ"; "τ"; "υ"; "φ"; "χ"; "ψ"; "ω"]

let type_variable k =
  let count = List.length letters in
  let letter = List.nth letters (k mod count) in
  if k < count then letter
  else
    let subscripts = [|"₀"; "₁"; "₂"; "₃"; "₄"; "₅"; "₆"; "₇"; "₈"; "₉"|] in
    let digits = string_of_int (k / count) in
    letter ^ String.concat "" (List.init (String.length digits) (fun i ->
        subscripts.(Char.code digits.[i] - Char.code '0')))

let entry (vector : _ Generated.Data.Vector.Basic.vector) k =
  if k < Smt_solve.small vector.size then Persistent_array.get vector.storage k else None

let rec written_sort : Elaboration.written_sort -> string = function
  | WrittenSymbol name -> Smt_solve.text_of name
  | WrittenBitVector width -> Printf.sprintf "(_ BitVec %s)" (Graded_rational.natural_decimal width)
  | WrittenApplication (name, arguments) ->
      "(" ^ String.concat " " (Smt_solve.text_of name :: List.map written_sort arguments) ^ ")"

(* A symbol's name without the bars that may quote it. *)
let unquoted written =
  if String.length written >= 2 && written.[0] = '|' && written.[String.length written - 1] = '|'
  then String.sub written 1 (String.length written - 2) else written

(* A symbol's name as a Graded name: [s_] and the name, each character other
   than an ASCII letter, digit or [_] written as [_]. *)
let sanitized written =
  "s_" ^ String.map (function
      | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' as c -> c
      | _ -> '_') written

type reading = Formula | Value

type state = {
  problem : Elaboration.problem;
  taken : (string, unit) Hashtbl.t;
  symbols : (bool * int, string) Hashtbl.t;  (* Whether a function, and its number. *)
  mutable fixed : (string * string) list;  (* Each fixed variable and its type, latest first. *)
  mutable renamed : (string * string) list;  (* Latest first. *)
  mutable declared : symbol list;  (* Latest first. *)
  sort_variables : (int, string) Hashtbl.t;
  decidable : (int, bool) Hashtbl.t;
  mutable classical : bool;
  mutable widths : int list;  (* The bit-vector widths used, latest first. *)
  mutable resizings : resizing list;  (* Latest first. *)
  mutable lets : int;
  laws : (law, unit) Hashtbl.t;  (* The laws of the decision operations used. *)
  mutable drops : int list;  (* The conditions decided by [drop], latest first. *)
}

let cite state law = Hashtbl.replace state.laws law ()

let node state k = Table.node_at state.problem.terms (Graded_rational.natural_of_small k)
let arguments state k = List.map Smt_solve.small (node state k).arguments

(* A node, or what the proxies above it denote. *)
let rec resolve state k = match[@warning "-4"] (node state k).operator with
  | Proxy -> (match arguments state k with [a] -> resolve state a | _ -> k)
  | _ -> k

let resolved_arguments state k = List.map (resolve state) (arguments state k)

let fresh state base =
  let rec go n =
    let name = if n = 1 then base else Printf.sprintf "%s_%d" base n in
    if Hashtbl.mem state.taken name then go (n + 1) else name in
  let name = go 1 in
  Hashtbl.replace state.taken name ();
  name

let rec type_of state (sort : Generated.Logic.SMT.Terms.Sort.sort) = match sort with
  | Boolean -> "bool"
  | Integer -> "ℤ"
  | Real -> state.classical <- true; "ℝ"
  | Uninterpreted k ->
      let k = Smt_solve.small k in
      (match Hashtbl.find_opt state.sort_variables k with
       | Some variable -> variable
       | None ->
           let variable = type_variable k in
           Hashtbl.replace state.sort_variables k variable;
           variable)
  | BitVector width ->
      let small = Smt_solve.small width in
      if not (List.mem small state.widths) then state.widths <- small :: state.widths;
      "word " ^ Graded_rational.natural_decimal width
  | ArraySort (_, _) -> outside "an array term"
  | Datatype _ -> outside "a datatype term"
  | String -> outside "a string term"
  | RegularLanguage -> outside "a regular-language term"

and sort_of state k = (node state k).sort

(* The sort of a symbol's argument or value, among those {!type_of} admits. *)
and value_sort : Generated.Logic.SMT.Terms.Sort.sort -> value_sort = function
  | Boolean -> Boolean
  | Integer -> Integer
  | Real -> Real
  | Uninterpreted k -> Declared (Smt_solve.small k)
  | BitVector width -> BitVector (Smt_solve.small width)
  | ArraySort (_, _) | Datatype _ | String | RegularLanguage ->
      invalid_arg "Smtlib_statement.value_sort"

(* The fixed variable of a declared constant or function, named on first use. *)
and symbol state ~function_ k =
  let number = Smt_solve.small (match[@warning "-4"] (node state k).operator with
      | Constant n | Function n -> n
      | _ -> invalid_arg "Smtlib_statement.symbol") in
  match Hashtbl.find_opt state.symbols (function_, number) with
  | Some name -> name
  | None ->
      let names =
        if function_ then state.problem.function_names else state.problem.constant_names in
      let written = Option.fold ~none:(Printf.sprintf "symbol%d" number)
          ~some:(fun name -> unquoted (Smt_solve.text_of name)) (entry names number) in
      let name = fresh state (sanitized written) in
      if name <> "s_" ^ written then state.renamed <- (name, written) :: state.renamed;
      let domain =
        if function_ then List.map (fun a -> type_of state (sort_of state a)) (arguments state k)
        else [] in
      let ty = String.concat " → " (domain @ [type_of state (sort_of state k)]) in
      let arguments = if function_ then List.map (fun a -> value_sort (sort_of state a)) (arguments state k) else [] in
      state.declared <- {variable = name; name = written; arguments; result = value_sort (sort_of state k)}
                        :: state.declared;
      Hashtbl.replace state.symbols (function_, number) name;
      state.fixed <- (name, ty) :: state.fixed;
      name

module Bits = Generated.Logic.SMT.BitVector.Theory.Operator

(* A bit-vector operator, as SMT-LIB writes it. *)
let bits_name : Bits.operator -> string = function
  | Constant _ -> "a bit-vector literal" | Not -> "bvnot" | And -> "bvand" | Or -> "bvor"
  | Xor -> "bvxor" | Negate -> "bvneg" | Add -> "bvadd" | Subtract -> "bvsub" | Multiply -> "bvmul"
  | UnsignedDivide -> "bvudiv" | UnsignedRemainder -> "bvurem" | SignedDivide -> "bvsdiv"
  | SignedRemainder -> "bvsrem" | SignedModulo -> "bvsmod" | ShiftLeft -> "bvshl" | ShiftRight -> "bvlshr"
  | ArithmeticShiftRight -> "bvashr" | Extract _ -> "extract" | Concatenate -> "concat"
  | ZeroExtend _ -> "zero_extend" | SignExtend _ -> "sign_extend" | Repeat _ -> "repeat"
  | RotateLeft _ -> "rotate_left" | RotateRight _ -> "rotate_right" | UnsignedLess -> "bvult"
  | UnsignedLessEqual -> "bvule" | SignedLess -> "bvslt" | SignedLessEqual -> "bvsle"

(* An operator outside the translation, as SMT-LIB writes it. *)
let operator_phrase : Generated.Logic.SMT.Terms.Operator.operator -> string = function[@warning "-4"]
  | Absolute -> "the operator abs" | ToReal -> "the operator to_real"
  | ToInteger -> "the operator to_int" | IsInteger -> "the operator is_int"
  | Divisible _ -> "the operator divisible" | Select -> "the operator select"
  | Store -> "the operator store" | ConstantArray _ -> "a constant array"
  | Constructor _ -> "a datatype constructor" | Selector _ -> "a datatype selector"
  | Tester _ -> "a datatype tester" | Bits operator -> "the bit-vector operator " ^ bits_name operator
  | Text _ -> "a string operator" | _ -> "an operator"

let integer_arguments state k = match arguments state k with
  | a :: _ -> sort_of state a = Integer
  | [] -> false

let boolean_arguments state k = match arguments state k with
  | a :: _ -> sort_of state a = Boolean
  | [] -> false

(* Whether a Boolean node has a decision built from truth values alone. *)
let rec decidable state k =
  match Hashtbl.find_opt state.decidable k with
  | Some known -> known
  | None ->
      let all () = List.for_all (decidable state) (resolved_arguments state k) in
      let known = match[@warning "-4"] (node state k).operator with
        | Truth | Falsity | Constant _ | Function _ -> true
        | Not | And | Or | Implies | Iff | Xor | IfThenElse -> all ()
        | Equal | Distinct | Less | LessEqual | Greater | GreaterEqual -> integer_arguments state k
        | Proxy -> decidable state (resolve state k)
        | _ -> false in
      Hashtbl.replace state.decidable k known;
      known

let joined separator texts = "(" ^ String.concat separator texts ^ ")"

(* An operator applied to its operands in turn, as binary applications
   nested to the right or to the left, each in parentheses: a long chain of
   one infix operator costs the parser more than its nesting does. *)
let rec right_nested ~empty separator = function
  | [] -> empty
  | [a] -> a
  | a :: rest -> "(" ^ a ^ separator ^ right_nested ~empty separator rest ^ ")"

let left_nested separator = function
  | a :: rest -> List.fold_left (fun left b -> "(" ^ left ^ separator ^ b ^ ")") a rest
  | [] -> invalid_arg "Smtlib_statement.left_nested"

(* Each pair of the arguments, flattened, so that every use of an argument
   is a part of its own; and back. *)
let pairwise arguments =
  let rec go = function
    | [] -> []
    | a :: rest -> List.concat_map (fun b -> [a; b]) rest @ go rest in
  go arguments

let rec pairs = function
  | a :: b :: rest -> (a, b) :: pairs rest
  | _ -> []

let binary k = function
  | [a; b] -> a, b
  | _ -> invalid_arg (Printf.sprintf "Smtlib_statement: node %d is not binary" k)

let numeral state k q =
  let sort = sort_of state k in
  let ty = type_of state sort in
  let numerator = Graded_rational.numerator q in
  let denominator = Graded_rational.denominator q in
  let magnitude = Z.to_string (Z.abs numerator) in
  let text = match[@warning "-4"] sort with
    | Integer when Graded_rational.equal_natural denominator (Graded_rational.natural_of_small 1) ->
        Printf.sprintf "(%s : ℤ)" magnitude
    | Real when Graded_rational.equal_natural denominator (Graded_rational.natural_of_small 1) ->
        Printf.sprintf "(%s : ℝ)" magnitude
    | Real -> Printf.sprintf "(%s / %s : ℝ)" magnitude (Graded_rational.natural_decimal denominator)
    | _ -> outside ("a numeral at " ^ ty) in
  if Z.sign numerator < 0 then "(- " ^ text ^ ")" else text

(* Whether a divisor is a nonzero numeral or the negation of one. *)
let check_divisor state d =
  let rec value d = match[@warning "-4"] (node state d).operator, arguments state d with
    | Numeral q, [] -> Some q
    | Negate, [a] -> value a
    | _ -> None in
  match value d with
  | None -> raise (Refused "division by a non-numeral")
  | Some q when Graded_rational.equal q Graded_rational.zero -> raise (Refused "division by zero")
  | Some _ -> ()

(* The parts of a bit-vector term: a word operation on its arguments'
   words, at the word type of its result where the operation changes the
   width. These are the operations that smt's machine-word profile replays.
   A concatenation's own type is the sum of its operands' widths, so it is
   resized to the word type of that width, which the script's other terms
   of that width have. The quotients and the signed modulo are the word
   operations that are total as SMT-LIB's are: the unsigned quotient with
   all ones at a zero divisor, SMT-LIB's signed quotient and the remainder
   of floored division. *)
let bits state k (operator : Bits.operator) values =
  let unary f = values, (function [a] -> f a | _ -> invalid_arg "bits") in
  let infix symbol = values, (fun texts -> let a, b = binary k texts in "(" ^ a ^ symbol ^ b ^ ")") in
  let applied f = values, (fun texts -> let a, b = binary k texts in "(" ^ f ^ " " ^ a ^ " " ^ b ^ ")") in
  let result = type_of state (node state k).sort in
  let natural = Graded_rational.natural_decimal in
  (* An operation whose result has another width than an operand, recorded
     with the widths for its validation's laws. *)
  let record operation parameters =
    let width (sort : Generated.Logic.SMT.Terms.Sort.sort) = match[@warning "-4"] sort with
      | BitVector w -> Smt_solve.small w
      | _ -> invalid_arg "bits" in
    let resizing = {operation; parameters = List.map Smt_solve.small parameters;
                    operands = List.map (fun a -> width (sort_of state a)) (arguments state k);
                    width = width (node state k).sort} in
    if not (List.mem resizing state.resizings) then state.resizings <- resizing :: state.resizings in
  let resized operation parameters f =
    record operation parameters;
    unary (fun a -> "(" ^ f a ^ " : " ^ result ^ ")") in
  match[@warning "-4"] operator with
  | Constant (width, value) ->
      [], (fun _ -> Printf.sprintf "(%s : word %s)" (Graded_rational.natural_decimal value)
                      (Graded_rational.natural_decimal width))
  | Not -> unary (fun a -> "(NOT " ^ a ^ ")")
  | And -> infix " AND "
  | Or -> infix " OR "
  | Xor -> infix " XOR "
  | Negate -> unary (fun a -> "(- " ^ a ^ ")")
  | Add -> infix " + "
  | Subtract -> infix " - "
  | Multiply -> infix " * "
  | UnsignedRemainder -> infix " mod "
  | UnsignedDivide -> applied "divide_or_ones"
  | SignedDivide -> applied "signed_quotient"
  | SignedModulo -> applied "signed_modulo"
  | SignedRemainder -> applied "signed_remainder"
  | ShiftLeft -> values, (fun texts -> let a, b = binary k texts in "(" ^ a ^ " << unsigned " ^ b ^ ")")
  | ShiftRight -> values, (fun texts -> let a, b = binary k texts in "(" ^ a ^ " >> unsigned " ^ b ^ ")")
  | ArithmeticShiftRight ->
      values, (fun texts -> let a, b = binary k texts in "(" ^ a ^ " >>> unsigned " ^ b ^ ")")
  | Extract (high, low) ->
      resized "extract" [high; low] (fun a -> a ^ "[" ^ natural high ^ " : " ^ natural low ^ "]")
  | ZeroExtend k -> resized "zero_extend" [k] (fun a -> "resize " ^ a)
  | SignExtend k -> resized "sign_extend" [k] (fun a -> "signed_resize " ^ a)
  | Repeat k -> resized "repeat" [k] (fun a -> "repeat_digits " ^ a)
  | RotateLeft amount -> unary (fun a -> "(rotate_left " ^ a ^ " " ^ natural amount ^ ")")
  | RotateRight amount -> unary (fun a -> "(rotate_right " ^ a ^ " " ^ natural amount ^ ")")
  | Concatenate ->
      record "concatenate" [];
      values, (fun texts -> let a, b = binary k texts in "(resize (" ^ a ^ " ∥ " ^ b ^ ") : " ^ result ^ ")")
  | operator -> outside ("the bit-vector operator " ^ bits_name operator)

(* The parts of a node in a reading: what it reads of its arguments, once
   for each use, and how it is written from what they are written as. *)
let parts state (k, reading) =
  let n = node state k in
  let args = resolved_arguments state k in
  let formulas = List.map (fun a -> a, Formula) args in
  let values = List.map (fun a -> a, Value) args in
  let pairwise_formulas = List.map (fun a -> a, Formula) (pairwise args) in
  let pairwise_values = List.map (fun a -> a, Value) (pairwise args) in
  let repeated_last parts = match List.rev parts with
    | last :: _ -> parts @ [last]
    | [] -> parts in
  let fixed text = [], fun _ -> text in
  let boolean = n.sort = Boolean in
  ignore (type_of state n.sort);
  match reading with
  | Formula -> (
      match[@warning "-4"] n.operator with
      | Truth -> fixed "⊤"
      | Falsity -> fixed "⊥"
      | Not -> formulas, (function [a] -> "(¬" ^ a ^ ")" | _ -> invalid_arg "not")
      | And -> formulas, right_nested ~empty:"⊤" " ∧ "
      | Or -> formulas, right_nested ~empty:"⊥" " ∨ "
      | Implies -> formulas, (fun texts -> let a, b = binary k texts in "(" ^ a ^ " ⇒ " ^ b ^ ")")
      | Iff -> formulas, (fun texts -> let a, b = binary k texts in "(" ^ a ^ " ⇔ " ^ b ^ ")")
      | Xor -> formulas, (fun texts -> let a, b = binary k texts in "(¬(" ^ a ^ " ⇔ " ^ b ^ "))")
      | IfThenElse ->
          (match formulas with
           | [c; x; y] -> [c; x; c; y]
           | _ -> invalid_arg "ite"),
          (function
            | [c; x; c'; y] -> "((" ^ c ^ " ⇒ " ^ x ^ ") ∧ ((¬" ^ c' ^ ") ⇒ " ^ y ^ "))"
            | _ -> invalid_arg "ite")
      | Equal when boolean_arguments state k ->
          formulas, (fun texts -> let a, b = binary k texts in "(" ^ a ^ " ⇔ " ^ b ^ ")")
      | Equal -> values, (fun texts -> let a, b = binary k texts in "(" ^ a ^ " = " ^ b ^ ")")
      | Distinct when boolean_arguments state k ->
          pairwise_formulas, (fun texts ->
              right_nested ~empty:"⊤" " ∧ "
                (List.map (fun (a, b) -> "(¬(" ^ a ^ " ⇔ " ^ b ^ "))") (pairs texts)))
      | Distinct ->
          pairwise_values, (fun texts ->
              right_nested ~empty:"⊤" " ∧ "
                (List.map (fun (a, b) -> "(" ^ a ^ " ≠ " ^ b ^ ")") (pairs texts)))
      | Less | LessEqual | Greater | GreaterEqual ->
          let symbol = match[@warning "-4"] n.operator with
            | Less -> " < " | LessEqual -> " ≤ " | Greater -> " > " | _ -> " ≥ " in
          values, (fun texts -> let a, b = binary k texts in "(" ^ a ^ symbol ^ b ^ ")")
      | Bits ((UnsignedLess | UnsignedLessEqual | SignedLess | SignedLessEqual) as comparison) ->
          let symbol = match[@warning "-4"] comparison with
            | UnsignedLess -> " < " | UnsignedLessEqual -> " ≤ " | SignedLess -> " <ₛ " | _ -> " ≤ₛ " in
          values, (fun texts -> let a, b = binary k texts in "(" ^ a ^ symbol ^ b ^ ")")
      | Constant _ | Function _ ->
          [k, Value], (function [v] -> "(" ^ v ^ " = True)" | _ -> invalid_arg "atom")
      | Quantifier _ | Bound _ -> outside "a quantified formula"
      | operator -> outside (operator_phrase operator))
  | Value when boolean && not (decidable state k) ->
      state.classical <- true;
      cite state Lift_true;
      cite state Lift_false;
      if not (List.mem k state.drops) then state.drops <- k :: state.drops;
      [k, Formula], (function [c] -> "(drop " ^ c ^ ")" | _ -> invalid_arg "drop")
  | Value when boolean -> (
      let compare symbol ~swap =
        cite state (if symbol = " <? " then Less else Less_equal);
        values, (fun texts ->
            let a, b = binary k texts in
            let a, b = if swap then b, a else a, b in
            "(" ^ a ^ symbol ^ b ^ ")") in
      let equal a b =
        cite state Equal;
        "(" ^ a ^ " == " ^ b ^ ")" in
      match[@warning "-4"] n.operator with
      | Truth -> fixed "True"
      | Falsity -> fixed "False"
      | Not -> values, (function [a] -> "(notb " ^ a ^ ")" | _ -> invalid_arg "not")
      | And -> values, right_nested ~empty:"True" " && "
      | Or -> values, right_nested ~empty:"False" " || "
      | Implies ->
          values, (fun texts -> let a, b = binary k texts in "((notb " ^ a ^ ") || " ^ b ^ ")")
      | Iff -> repeated_last values, (function
          | [a; b; b'] -> "(if " ^ a ^ " then " ^ b ^ " else (notb " ^ b' ^ "))"
          | _ -> invalid_arg "iff")
      | Xor -> repeated_last values, (function
          | [a; b; b'] -> "(if " ^ a ^ " then (notb " ^ b ^ ") else " ^ b' ^ ")"
          | _ -> invalid_arg "xor")
      | IfThenElse -> values, (function
          | [c; x; y] -> "(if " ^ c ^ " then " ^ x ^ " else " ^ y ^ ")"
          | _ -> invalid_arg "ite")
      | Equal -> values, (fun texts -> let a, b = binary k texts in equal a b)
      | Distinct ->
          pairwise_values, (fun texts ->
              right_nested ~empty:"True" " && "
                (List.map (fun (a, b) -> "(notb " ^ equal a b ^ ")") (pairs texts)))
      | Less -> compare " <? " ~swap:false
      | LessEqual -> compare " ≤? " ~swap:false
      | Greater -> compare " <? " ~swap:true
      | GreaterEqual -> compare " ≤? " ~swap:true
      | Constant _ -> fixed (symbol state ~function_:false k)
      | Function _ ->
          let name = symbol state ~function_:true k in
          values, (fun texts -> joined " " (name :: texts))
      | operator -> outside (operator_phrase operator))
  | Value -> (
      let divide symbol =
        (match args with [_; d] -> check_divisor state d | _ -> ());
        values, (fun texts -> let a, b = binary k texts in "(" ^ a ^ symbol ^ b ^ ")") in
      match[@warning "-4"] n.operator with
      | Constant _ -> fixed (symbol state ~function_:false k)
      | Function _ ->
          let name = symbol state ~function_:true k in
          values, (fun texts -> joined " " (name :: texts))
      | Numeral q -> fixed (numeral state k q)
      | Add -> values, left_nested " + "
      | Multiply -> values, left_nested " * "
      | Subtract -> values, (fun texts -> let a, b = binary k texts in "(" ^ a ^ " - " ^ b ^ ")")
      | Negate -> values, (function [a] -> "(- " ^ a ^ ")" | _ -> invalid_arg "negate")
      | Divide -> divide " / "
      | IntegerDivide -> divide " div "
      | Modulo -> divide " mod "
      | IfThenElse -> values, (function
          | [c; x; y] -> "(if " ^ c ^ " then " ^ x ^ " else " ^ y ^ ")"
          | _ -> invalid_arg "ite")
      | Bits operator -> bits state k operator values
      | Bound _ | Quantifier _ -> outside "a quantified formula"
      | operator -> outside (operator_phrase operator))

(* The longest text a repeated subterm is written out again rather than
   named. *)
let shared_text_bytes = 32

(* An assertion as a formula, naming its repeated subterms by [let]. *)
let assertion state root =
  let key = resolve state root, Formula in
  let counts = Hashtbl.create 64 in
  let rec count key =
    let seen = Option.value (Hashtbl.find_opt counts key) ~default:0 in
    Hashtbl.replace counts key (seen + 1);
    if seen = 0 then List.iter count (fst (parts state key)) in
  count key;
  let written = Hashtbl.create 64 and bindings = ref [] in
  let rec write key =
    match Hashtbl.find_opt written key with
    | Some text -> text
    | None ->
        let children, build = parts state key in
        let text = build (List.map write children) in
        let text =
          if Hashtbl.find counts key >= 2 && String.length text > shared_text_bytes then begin
            state.lets <- state.lets + 1;
            let name = Printf.sprintf "t_%d" state.lets in
            bindings := (name, text) :: !bindings;
            name
          end else text in
        Hashtbl.replace written key text;
        text in
  let body = write key in
  match List.rev !bindings with
  | [] -> body
  | bindings ->
      let indent = String.make 11 ' ' in
      "(" ^ String.concat ("\n" ^ indent) (List.map (fun (name, value) ->
          Printf.sprintf "let %s = %s in" name value) bindings) ^ "\n" ^ indent ^ body ^ ")"

(* The longest condition, written without the statement's [let]s, at which
   a proof cites the law of [drop]. *)
let cited_condition_bytes = 65_536

exception Too_long

(* The facts a proof cites: the laws of the decision operations used, in
   the order of [law], with [lift]'s where a condition is decided by
   [drop], then the law of [drop] at each such condition, in order of first
   use, written out in full, since a proof's facts cannot name the [let]s of
   an assumption. *)
let facts state =
  let written = Hashtbl.create 64 in
  let rec write key =
    match Hashtbl.find_opt written key with
    | Some text -> text
    | None ->
        let children, build = parts state key in
        let text = build (List.map write children) in
        if String.length text > cited_condition_bytes then raise Too_long;
        Hashtbl.replace written key text;
        text in
  let laws = Hashtbl.fold (fun law () laws -> law :: laws) state.laws [] in
  let laws = List.map (fun law -> Law law) (List.sort compare laws) in
  match List.map (fun k -> Instance (Drop, write (k, Formula))) (List.rev state.drops) with
  | instances -> Ok (laws @ instances)
  | exception Too_long ->
      Error (Printf.sprintf "a condition decided by drop is longer than %d bytes without its lets"
               cited_condition_bytes)

(* The fixed variables, those of one type together, in order of first use. *)
let fixes_clauses fixed =
  let types = List.fold_left (fun types (_, ty) -> if List.mem ty types then types else ty :: types)
      [] fixed |> List.rev in
  List.map (fun ty ->
      let names = List.filter_map (fun (name, other) -> if other = ty then Some name else None)
          fixed in
      String.concat " " names ^ " : " ^ ty) types

let declaration state assertions =
  let fixes = fixes_clauses (List.rev state.fixed) in
  let clause first other index text = (if index = 0 then first else other) ^ text in
  String.concat "\n" (
    (if state.classical then "lemma (at grade C) script:" else "lemma script:")
    :: List.mapi (clause "    fixes " "      and ") fixes
    @ List.mapi (clause "  assumes " "      and ") assertions
    @ ["    shows ⊥"])

let translate (problem : Elaboration.problem) =
  let query = match problem.queries with
    | [query] -> query
    | _ -> raise (Refused "incremental script") in
  if query.query_facts <> [] || query.query_weakened <> [] then outside "a quantified formula";
  let state = {problem; taken = Hashtbl.create 64; symbols = Hashtbl.create 64; fixed = [];
               renamed = []; declared = []; sort_variables = Hashtbl.create 4;
               decidable = Hashtbl.create 64; classical = false; widths = []; resizings = []; lets = 0;
               laws = Hashtbl.create 4; drops = []} in
  let assertions = List.map (fun k -> assertion state (Smt_solve.small k)) query.query_assertions in
  let declaration = declaration state assertions in
  let facts = facts state in
  let sorts = Hashtbl.fold (fun k variable sorts -> (k, variable) :: sorts) state.sort_variables []
              |> List.sort compare
              |> List.map (fun (k, variable) ->
                  variable, Option.fold ~none:(Printf.sprintf "sort %d" k) ~some:written_sort
                    (entry problem.sort_names k)) in
  {sorts; renamed = List.rev state.renamed; symbols = List.rev state.declared; declaration;
   classical = state.classical; widths = List.sort compare state.widths;
   resizings = List.rev state.resizings; facts}

let of_script text =
  match require_single_query text with
  | exception Refused reason -> Error reason
  | () ->
      let bytes = Smt_solve.bytes_of text in
      match Script.elaborate_script bytes with
      | Inl error ->
          Error ("the front end refuses the script: "
                 ^ String.trim (Smt_solve.text_of (Responses.elaboration_error_text bytes error)))
      | Inr problem ->
          match translate problem with
          | statement -> Ok statement
          | exception Refused reason -> Error reason
          (* The front end hands over every operator in binary form, with
             the arity its sort gives it; a problem otherwise is a defect
             of the translation, said as such rather than escaping. *)
          | exception Invalid_argument shape ->
              Error ("the translation met a problem of a shape the front end does not produce, a defect of the translation: " ^ shape)

let source ~imports (statement : statement) =
  let imports = List.map (fun theory -> "open import " ^ theory) imports in
  let sorts = List.map (fun (variable, written) ->
      Printf.sprintf "// %s is the declared sort %s" variable written) statement.sorts in
  let renamed = List.map (fun (name, written) ->
      Printf.sprintf "// %s is the declared symbol %s" name written) statement.renamed in
  String.concat "\n\n" (List.filter (fun part -> part <> "") [
      String.concat "\n" imports; String.concat "\n" (sorts @ renamed); statement.declaration])
  ^ "\n"
