(** The generated SMT engine on an SMT-LIB script; see smt_solve.mli. *)
module Json = Graded_wire.Json
module Generated = Graded_solvers.Smt_engine
module Elaboration = Generated.Logic.SMT.SMTLIB.Elaboration.Basic
module Solve = Generated.Logic.SMT.SMTLIB.Solve
module Responses = Generated.Logic.SMT.SMTLIB.Responses
module Engine = Generated.Logic.SMT.Engine
module Certificate = Generated.Logic.SMT.Certificate.Basic
module Steps = Generated.Logic.Propositional.CNF.Proof.LRAT
module Table = Generated.Logic.SMT.Terms.Table
module Value = Generated.Logic.SMT.Terms.Value
module Core = Generated.Logic.SMT.Core

let small value = match Graded_rational.natural_index value with
  | Some small -> small
  | None -> max_int

let bytes_of text =
  Generated.Data.Bytes.Basic.of_list (List.init (String.length text) (fun offset ->
      Graded_rational.natural_of_small (Char.code text.[offset])))

let text_of codes =
  let buffer = Buffer.create 64 in
  List.iter (fun code -> let code = small code in
              Buffer.add_char buffer (if code < 256 then Char.chr code else '?')) codes;
  Buffer.contents buffer

let error_name (error : Elaboration.elaboration_error) = match error with
  | Syntax _ -> "Syntax", None
  | UnknownSymbol offset -> "UnknownSymbol", Some offset
  | UnknownSort offset -> "UnknownSort", Some offset
  | IllSorted offset -> "IllSorted", Some offset
  | Ambiguous offset -> "Ambiguous", Some offset
  | Redeclared offset -> "Redeclared", Some offset
  | Uninhabited offset -> "Uninhabited", Some offset
  | Inexhaustive offset -> "Inexhaustive", Some offset
  | Unbalanced offset -> "Unbalanced", Some offset
  | NotFormula offset -> "NotFormula", Some offset
  | Unsupported offset -> "Unsupported", Some offset
  | Malformed offset -> "Malformed", Some offset

exception Out_of_time

let monitored ?(clock = Unix.gettimeofday) ~deadline work =
  let ticks = ref 0 in
  let charge steps =
    let before = !ticks in
    ticks := before + steps;
    if before lsr 16 <> !ticks lsr 16 && clock () > deadline then raise Out_of_time in
  let started = clock () in
  let result = match Solver_control.with_charge ~charge work with
    | value -> Some value
    | exception Out_of_time -> None in
  result, !ticks, clock () -. started

module Model = struct
  type value =
    | Truth of bool
    | Integer of Z.t
    | Real of Z.t * Z.t
    | Word of int * Z.t
    | Element of int * int

  type entry = {
    symbol : string;
    arguments : value list;
    result : value;
  }
end

(* The names of a problem's constants or functions, by number. *)
let names (vector : _ Generated.Data.Vector.Basic.vector) =
  Array.of_list (List.map text_of (Generated.Persistent_array.to_list vector.storage))

type model_check =
  | Passed
  | Partial of int
  | Unchecked of int

type answer =
  | Unsat of string option
  | Sat of model_check
  | Unknown of string
  | Invalid_model
  | Invalid_refutation of string
  | Timeout
  | Unsupported of string

let answer_text = function
  | Unsat _ -> "unsat"
  | Sat _ -> "sat"
  | Unknown _ -> "unknown"
  | Invalid_model -> "invalid-model"
  | Invalid_refutation _ -> "invalid-refutation"
  | Timeout -> "timeout"
  | Unsupported _ -> "unsupported"

type run = {
  answer : answer;
  expected : string option;
  logic : string option;
  seconds : float;
  ticks : int;
  fields : (string * Json.t) list;
  model : Model.entry list option;
}

(* A string lemma's kind, by its constructor. *)
let string_kind : Generated.Logic.SMT.Strings.Theory.Certificate.string_lemma -> string = function
  | LengthNonnegative _ -> "length_nonnegative"
  | LengthConcatenation _ -> "length_concatenation"
  | LengthLiteral _ -> "length_literal"
  | EmptyLength _ -> "empty_length"
  | Associate _ -> "associate"
  | Cycle _ -> "cycle"
  | Unify _ -> "unify"
  | EndpointEmpty _ -> "endpoint_empty"
  | EndpointConflict _ -> "endpoint_conflict"
  | LetterConflict _ -> "letter_conflict"
  | AtomSplit _ -> "atom_split"
  | LetterSplit _ -> "letter_split"
  | Loop _ -> "loop"
  | Disequality _ -> "disequality"
  | Evaluate _ -> "evaluate"
  | Reduction _ -> "reduction"
  | Unfold _ -> "unfold"
  | UnfoldNegated _ -> "unfold_negated"
  | NoCommonWord _ -> "no_common_word"
  | StarSlice _ -> "star_slice"
  | StarAppend _ -> "star_append"
  | Derive _ -> "derive"
  | DeriveNegated _ -> "derive_negated"
  | StarFactor _ -> "star_factor"

let lemma_kind (leaf : Certificate.leaf) = match leaf with
  | Congruence _ -> "congruence" | Farkas _ -> "farkas" | Integer _ -> "integer"
  | Product _ -> "product" | Array _ -> "array" | Datatype _ -> "datatype" | Blast _ -> "blast"
  | WordEquation -> "word_equation" | String lemma -> "string_" ^ string_kind lemma
  | Instance _ -> "instance" | Rewrite _ -> "rewrite" | Skolem _ -> "skolem"

(* The proof steps of a refutation and its lemmas by kind, over the flat
   refutations of its case splits and symmetry breakings, with the number of
   breakings and of their steps. *)
let certificate_statistics certificate =
  let counts = Hashtbl.create 16 in
  let add key amount =
    Hashtbl.replace counts key (amount + Option.value ~default:0 (Hashtbl.find_opt counts key)) in
  let step : Certificate.leaf Steps.step -> unit = function
    | Add _ -> add "steps" 1; add "additions" 1
    | Lemma (_, _, leaf) -> add "steps" 1; add (lemma_kind leaf ^ "_lemmas") 1
    | Delete identifiers -> add "steps" 1; add "deleted" (List.length identifiers) in
  let rec refutation : _ Certificate.certificate -> unit = function
    | Refutation (_, _, _, steps) -> List.iter step steps
    | Cases (_, branches) -> add "case_splits" 1; cases branches
    | Symmetric (_, steps, inner) ->
        add "symmetry_breakings" 1; add "breaking_steps" (List.length steps); refutation inner
  and cases : _ Certificate.branches -> unit = function
    | Covered -> ()
    | Branch (_, certificate, rest) -> refutation certificate; cases rest in
  refutation certificate;
  let fixed = ["steps"; "additions"; "congruence_lemmas"; "farkas_lemmas"; "deleted"] in
  let others = Hashtbl.fold (fun key _ keys -> if List.mem key fixed then keys else key :: keys)
      counts [] in
  Json.Object (List.map (fun key ->
      key, Json.integer (Option.value ~default:0 (Hashtbl.find_opt counts key)))
      (fixed @ List.sort String.compare others))

(* An untrusted check of a model against the formulas of its query. Each
   formula is evaluated over the values that the model gives to terms: the
   Boolean connectives, equality, distinctness, conditionals, arithmetic and
   comparisons, division, [div] and [mod] by nonzero values, absolute values,
   integer parts, integrality and divisibility, the bit-vector operators and
   comparisons, reads, writes and constant arrays, datatype constructions,
   tests and selections, and string operations, with regular-language
   membership and replacement on short words ([Strings.regular_bound]), are
   computed here, not read from the model. A division by zero, and a selection
   from another constructor's value, are the model's to define. A free constant's value, and a function's value at its arguments,
   are what the model defines, whatever their sort: applications of one
   function to arguments of the same values must have the same value. Any
   other term, a formula or not, is read from the model as a leaf, which the
   check takes on trust. The operators of the terms that are left without a
   value are counted in [unvalued]. *)
type model_evaluation = {
  violations : int;
  unchecked : int;
  leaves : int;
  unvalued : (string * int) list;
  entries : Model.entry list option;
}

(* Bit-vector words as their width and their value below two to the width. *)
let word_of (value : Value.value) = match[@warning "-4"] value with
  | Word (width, bits) ->
      Option.map (fun width -> width, Graded_rational.integer_of_natural bits)
        (Graded_rational.natural_index width)
  | _ -> None

let modulus width = Z.shift_left Z.one width

let make_word width bits : Value.value option =
  Option.map (fun bits -> (Word (Graded_rational.natural_of_small width, bits) : Value.value))
    (Graded_rational.natural_of_integer (Z.erem bits (modulus width)))

let signed width bits = if Z.testbit bits (width - 1) then Z.sub bits (modulus width) else bits

(* The value of a bit-vector application of the width [width] on the words
   [arguments], as SMT-LIB defines it. *)
let bits_value (operator : Generated.Logic.SMT.Terms.Operator.operator) width arguments =
  let all_ones = Z.pred (modulus width) in
  let fold f = match arguments with
    | (_, first) :: rest -> Some (List.fold_left (fun acc (_, x) -> f acc x) first rest)
    | [] -> None in
  let amount y f = if Z.geq y (Z.of_int width) then None else Some (f (Z.to_int y)) in
  let result = match[@warning "-4"] operator with
    | Bits operator ->
        (match[@warning "-4"] operator, arguments with
        | Constant (_, bits), [] -> Some (Graded_rational.integer_of_natural bits)
        | Not, [(_, x)] -> Some (Z.logxor all_ones x)
        | And, _ -> fold Z.logand
        | Or, _ -> fold Z.logor
        | Xor, _ -> fold Z.logxor
        | Negate, [(_, x)] -> Some (Z.neg x)
        | Add, _ -> fold Z.add
        | Subtract, [(_, x)] -> Some (Z.neg x)
        | Subtract, _ -> fold Z.sub
        | Multiply, _ -> fold Z.mul
        | UnsignedDivide, [(_, x); (_, y)] ->
            Some (if Z.equal y Z.zero then all_ones else Z.div x y)
        | UnsignedRemainder, [(_, x); (_, y)] -> Some (if Z.equal y Z.zero then x else Z.rem x y)
        | SignedDivide, [(_, x); (_, y)] ->
            let x = signed width x and y = signed width y in
            Some (if Z.equal y Z.zero then (if Z.sign x < 0 then Z.one else Z.minus_one)
                  else Z.div x y)
        | SignedRemainder, [(_, x); (_, y)] ->
            Some (if Z.equal y Z.zero then x else Z.rem (signed width x) (signed width y))
        | SignedModulo, [(_, x); (_, y)] ->
            if Z.equal y Z.zero then Some x
            else
              let y = signed width y in
              let r = Z.rem (signed width x) y in
              Some (if Z.equal r Z.zero || Z.sign r = Z.sign y then r else Z.add r y)
        | ShiftLeft, [(_, x); (_, y)] ->
            Some (Option.value ~default:Z.zero (amount y (fun k -> Z.shift_left x k)))
        | ShiftRight, [(_, x); (_, y)] ->
            Some (Option.value ~default:Z.zero (amount y (fun k -> Z.shift_right x k)))
        | ArithmeticShiftRight, [(_, x); (_, y)] ->
            let x = signed width x in
            Some (Option.value ~default:(if Z.sign x < 0 then all_ones else Z.zero)
                    (amount y (fun k -> Z.shift_right x k)))
        | Extract (_, low), [(_, x)] -> Some (Z.shift_right x (small low))
        | Concatenate, _ ->
            Some (List.fold_left (fun acc (w, x) -> Z.logor (Z.shift_left acc w) x) Z.zero
                    arguments)
        | ZeroExtend _, [(_, x)] -> Some x
        | SignExtend _, [(w, x)] -> Some (signed w x)
        | Repeat k, [(w, x)] ->
            Some (List.fold_left (fun acc _ -> Z.logor (Z.shift_left acc w) x) Z.zero
                    (List.init (small k) Fun.id))
        | RotateLeft k, [(w, x)] when w > 0 ->
            let k = small k mod w in
            Some (Z.logor (Z.shift_left x k) (Z.shift_right x (w - k)))
        | RotateRight k, [(w, x)] when w > 0 ->
            let k = (w - small k mod w) mod w in
            Some (Z.logor (Z.shift_left x k) (Z.shift_right x (w - k)))
        | _ -> None)
    | _ -> None in
  Option.bind result (make_word width)

(* A bit-vector comparison on two words. *)
let bits_truth (operator : Generated.Logic.SMT.Terms.Operator.operator) arguments =
  match[@warning "-4"] operator with
  | Bits operator -> (match[@warning "-4"] operator, arguments with
      | UnsignedLess, [(_, x); (_, y)] -> Some (Z.lt x y)
      | UnsignedLessEqual, [(_, x); (_, y)] -> Some (Z.leq x y)
      | SignedLess, [(w, x); (_, y)] -> Some (Z.lt (signed w x) (signed w y))
      | SignedLessEqual, [(w, x); (_, y)] -> Some (Z.leq (signed w x) (signed w y))
      | _ -> None)
  | _ -> None

(* Array values are a uniform array updated at indices, newest first. *)
let rec same_value (left : Value.value) (right : Value.value) = match[@warning "-4"] left, right with
  | Number a, Number b -> Graded_rational.equal a b
  | Word (w, a), Word (w', b) ->
      Graded_rational.equal_natural w w' && Graded_rational.equal_natural a b
  | (Uniform _ | Update _), (Uniform _ | Update _) -> same_array left right
  | Construction (c, xs), Construction (d, ys) ->
      Graded_rational.equal_natural c d && List.compare_lengths xs ys = 0
      && List.for_all2 same_value xs ys
  | _ -> left = right

and read_array (array : Value.value) index = match[@warning "-4"] array with
  | Uniform element -> Some element
  | Update (base, at, element) ->
      if same_value at index then Some element else read_array base index
  | _ -> None

(* Two arrays are equal when they agree at every index either updates and
   their defaults agree, or the updated indices cover a finite index sort. *)
and same_array left right =
  let rec indices (array : Value.value) found = match[@warning "-4"] array with
    | Update (base, at, _) ->
        indices base (if List.exists (same_value at) found then found else at :: found)
    | _ -> found in
  let rec default (array : Value.value) = match[@warning "-4"] array with
    | Update (base, _, _) -> default base
    | Uniform element -> Some element
    | _ -> None in
  let at = indices left (indices right []) in
  let agree index = match read_array left index, read_array right index with
    | Some x, Some y -> same_value x y
    | _ -> false in
  let covered = match[@warning "-4"] at with
    | (Word (width, _) : Value.value) :: _ ->
        (match Graded_rational.natural_index width with
         | Some width when width < 30 -> List.length at = 1 lsl width
         | _ -> false)
    | (Logical _ : Value.value) :: _ -> List.length at = 2
    | _ -> false in
  List.for_all agree at
  && (covered || match default left, default right with
      | Some x, Some y -> same_value x y
      | _ -> false)

(* The name of an operator, for the count of terms left without a value. *)
let operator_name (operator : Generated.Logic.SMT.Terms.Operator.operator) = match[@warning "-4"] operator with
  | Constant _ -> "constant" | Function _ -> "function" | Select -> "select" | Store -> "store"
  | ConstantArray _ -> "const-array" | Bits _ -> "bit-vector operator"
  | Constructor _ -> "constructor" | Selector _ -> "selector" | Tester _ -> "tester"
  | Text _ -> "string operator" | Bound _ -> "bound variable" | Quantifier _ -> "quantifier"
  | Equal | Distinct -> "equality" | IfThenElse -> "ite"
  | Divide | IntegerDivide | Modulo | Absolute | ToInteger | IsInteger | Divisible _ ->
      "arithmetic operator"
  | _ -> "other"

let rec pairs = function
  | [] -> []
  | x :: rest -> List.map (fun y -> x, y) rest @ pairs rest

(* The constructor and the position of the field that each selector of a
   problem's datatypes reads, by the selector's number. *)
let selectors (problem : Elaboration.problem) =
  let signature = problem.datatypes in
  let numbers array = Array.of_list (List.map small (Generated.Persistent_array.to_list array)) in
  let first_fields = numbers signature.first_fields and arities = numbers signature.arities
  and field_selectors = numbers signature.field_selectors in
  let found = Hashtbl.create 16 in
  Array.iteri (fun constructor arity ->
      for position = 0 to arity - 1 do
        let field = first_fields.(constructor) + position in
        if field < Array.length field_selectors && field_selectors.(field) > 0 then
          Hashtbl.replace found (field_selectors.(field) - 1) (constructor, position)
      done) arities;
  found

(* Strings as arrays of character codes, as SMT-LIB 2.6 defines their
   operations, and integers clamped to [int] where they index a string. *)
module Strings = struct
  module Regular = Generated.Computability.FormalLanguage.Regular.Expression.Extended.Basic

  let of_value (value : Value.value) = match[@warning "-4"] value with
    | Characters codes -> Some (Array.of_list (List.map small codes))
    | _ -> None

  let value codes : Value.value =
    Characters (List.map Graded_rational.natural_of_small (Array.to_list codes))

  let index q =
    let z = Graded_rational.numerator q in
    if Z.fits_int z then Z.to_int z else if Z.sign z > 0 then max_int else min_int

  let number n : Value.value = Number (Graded_rational.from_integer (Z.of_int n))

  let occurs s t i =
    let n = Array.length t in
    i >= 0 && i <= Array.length s - n
    && (let rec go k = k = n || (s.(i + k) = t.(k) && go (k + 1)) in go 0)

  (* The least position at least [i] at which [t] occurs in [s], or -1. *)
  let index_of s t i =
    let rec go j =
      if j > Array.length s - Array.length t then -1 else if occurs s t j then j else go (j + 1) in
    if i < 0 || i > Array.length s then -1 else go i

  let slice s i j = Array.sub s i (j - i)

  let substring s i n =
    let length = Array.length s in
    if i < 0 || i >= length || n <= 0 then [||]
    else slice s i (if n > length - i then length else i + n)

  let replace s t u =
    if Array.length t = 0 then Array.append u s
    else match index_of s t 0 with
      | -1 -> s
      | j -> Array.concat [slice s 0 j; u; slice s (j + Array.length t) (Array.length s)]

  let replace_all s t u =
    if Array.length t = 0 then s
    else
      let rec go i pieces = match index_of s t i with
        | -1 -> Array.concat (List.rev (slice s i (Array.length s) :: pieces))
        | j -> go (j + Array.length t) (u :: slice s i j :: pieces) in
      go 0 []

  let compare s t = Stdlib.compare (Array.to_list s) (Array.to_list t)

  let digit c = c >= 48 && c <= 57

  let to_integer s =
    if Array.length s = 0 || not (Array.for_all digit s) then Z.minus_one
    else Z.of_string (String.init (Array.length s) (fun k -> Char.chr s.(k)))

  let of_integer z =
    if Z.sign z < 0 then [||]
    else let text = Z.to_string z in Array.init (String.length text) (fun k -> Char.code text.[k])

  (* The longest word whose regular-language operations are evaluated; a
     longer one is read from the model. *)
  let regular_bound = 32

  (* Which factors [w[i, j)] of a word a regular expression accepts, for
     [0 <= i <= j <= n]. *)
  let factors w r =
    let n = Array.length w in
    let make holds =
      Array.init (n + 1) (fun i -> Array.init (n + 1) (fun j -> i <= j && holds i j)) in
    let epsilon = make (fun i j -> i = j) in
    let product a b = make (fun i j ->
        let rec go k = k <= j && ((a.(i).(k) && b.(k).(j)) || go (k + 1)) in go i) in
    let star a =
      let closure = Array.map Array.copy epsilon in
      for j = 0 to n do
        for i = j downto 0 do
          let rec go k = k <= j && ((k > i && a.(i).(k) && closure.(k).(j)) || go (k + 1)) in
          if not closure.(i).(j) then closure.(i).(j) <- go i
        done
      done;
      closure in
    let rec go (r : Regular.regex) =
      match r with
      | Empty -> make (fun _ _ -> false)
      | Epsilon -> epsilon
      | Characters intervals ->
          make (fun i j -> j = i + 1 && List.exists (fun (Generated.Interval (low, high)) ->
              small low <= w.(i) && w.(i) <= small high) intervals)
      | Concatenate (a, b) -> product (go a) (go b)
      | Union (a, b) -> let a = go a and b = go b in make (fun i j -> a.(i).(j) || b.(i).(j))
      | Intersect (a, b) -> let a = go a and b = go b in make (fun i j -> a.(i).(j) && b.(i).(j))
      | Complement a -> let a = go a in make (fun i j -> not a.(i).(j))
      | Star a -> star (go a)
      | Repeat (a, low, high) ->
          (* Beyond n factors a power accepts no further word of length at
             most n, whether or not the expression accepts the empty word. *)
          let low = small low and high = small high in
          if high < low then make (fun _ _ -> false)
          else
            let a = go a and low = min low (n + 1) and high = min high (n + 1) in
            let rec powers k power union =
              let union =
                if k >= low then make (fun i j -> union.(i).(j) || power.(i).(j)) else union in
              if k = high then union else powers (k + 1) (product power a) union in
            powers 0 epsilon (make (fun _ _ -> false)) in
    go r

  (* The first factor that the expression accepts, by its start and then its
     length, nonempty when asked. *)
  let first_match ?(nonempty = false) m n from =
    let rec start i =
      if i > n then None
      else
        let rec stop j =
          if j > n then start (i + 1)
          else if m.(i).(j) && (not nonempty || j > i) then Some (i, j)
          else stop (j + 1) in
        stop i in
    start from

  let replace_regular s m u =
    match first_match m (Array.length s) 0 with
    | None -> s
    | Some (i, j) -> Array.concat [slice s 0 i; u; slice s j (Array.length s)]

  let replace_regular_all s m u =
    let n = Array.length s in
    let rec go i pieces = match first_match ~nonempty:true m n i with
      | None -> Array.concat (List.rev (slice s i n :: pieces))
      | Some (j, k) -> go k (u :: slice s i j :: pieces) in
    go 0 []
end

(* An operation on integers, on rationals that are integers. *)
let integral operation a b =
  Graded_rational.from_integer
    (operation (Graded_rational.numerator a) (Graded_rational.numerator b))

let check_model (problem : Elaboration.problem) formulas outcome =
  let table = problem.terms in
  let node_of k = Table.node_at table (Graded_rational.natural_of_small k) in
  let model k = Core.Solver.model_value outcome (Graded_rational.natural_of_small k) in
  let leaves = ref 0 in
  let selectors = selectors problem in
  let read k = match[@warning "-4"] (node_of k).operator with
    | Constant _ | Function _ -> model k
    | _ -> incr leaves; model k in
  let unvalued = Hashtbl.create 8 in
  let missing k =
    let name = operator_name (node_of k).operator in
    Hashtbl.replace unvalued name (1 + Option.value ~default:0 (Hashtbl.find_opt unvalued name)) in
  let truths = Hashtbl.create 256 in
  let values = Hashtbl.create 256 in
  let memo cache compute k = match Hashtbl.find_opt cache k with
    | Some result -> result
    | None -> let result = compute k in Hashtbl.replace cache k result; result in
  let all results = List.fold_left (fun found result -> match found, result with
      | Some xs, Some x -> Some (x :: xs)
      | _ -> None) (Some []) results |> Option.map List.rev in
  let rec truth k = memo truths compute_truth k
  and value k = memo values compute_value k
  and leaf k = match[@warning "-4"] read k with Some (Logical b) -> Some b | _ -> missing k; None
  and from_model k = match read k with Some v -> Some v | None -> missing k; None
  and rational k = match[@warning "-4"] value k with Some (Number q) -> Some q | _ -> None
  and text k = Option.bind (value k) Strings.of_value
  and texts ks = all (List.map text ks)
  (* The factors of a word, at most [Strings.regular_bound] long, that the
     ground regular language at [r] accepts. *)
  and language w r = match[@warning "-4"] (node_of r).operator with
    | Text (Regex expression) when Array.length w <= Strings.regular_bound ->
        Some (Strings.factors w expression)
    | _ -> None
  (* The quotient of a chain of divisions from the left, each by a nonzero
     value; one by zero is the model's to define. *)
  and quotient k step ks = match numbers ks with
    | Some (first :: (_ :: _ as divisors)) ->
        if List.exists (Graded_rational.equal Graded_rational.zero) divisors then from_model k
        else Some (Number (List.fold_left step first divisors) : Value.value)
    | Some _ | None -> None
  and words ks =
    Option.bind (all (List.map value ks)) (fun vs -> all (List.map word_of vs))
  and numbers ks =
    Option.bind (all (List.map value ks)) (fun vs ->
        all (List.map (fun (v : Value.value) -> match[@warning "-4"] v with Number q -> Some q | _ -> None) vs))
  and compare_chain holds ks =
    Option.map (fun qs ->
        let rec chain = function
          | a :: (b :: _ as rest) -> holds (Graded_rational.compare a b) && chain rest
          | _ -> true in
        chain qs) (numbers ks)
  and compute_truth k =
    let ({operator; arguments; _} : Table.node) = node_of k in
    let ks = List.map small arguments in
    let truths () = all (List.map truth ks) in
    match[@warning "-4"] operator, ks with
    | Truth, _ -> Some true
    | Falsity, _ -> Some false
    | Not, [a] -> Option.map not (truth a)
    | And, _ -> Option.map (List.for_all Fun.id) (truths ())
    | Or, _ -> Option.map (List.exists Fun.id) (truths ())
    | Xor, _ -> Option.map (List.fold_left (<>) false) (truths ())
    | Implies, _ ->
        Option.map (fun bs ->
            let rec chain = function
              | [] -> true
              | [b] -> b
              | b :: rest -> not b || chain rest in
            chain bs) (truths ())
    | Iff, _ -> Option.map (fun bs -> List.for_all (( = ) (List.hd bs)) bs) (truths ())
    | IfThenElse, [c; a; b] ->
        Option.bind (truth c) (fun holds -> truth (if holds then a else b))
    | Proxy, [a] -> truth a
    | Equal, _ ->
        Option.map (fun vs -> List.for_all (fun (x, y) -> same_value x y) (pairs vs))
          (all (List.map value ks))
    | Distinct, _ ->
        Option.map (fun vs -> List.for_all (fun (x, y) -> not (same_value x y)) (pairs vs))
          (all (List.map value ks))
    | LessEqual, _ -> compare_chain (fun c -> c <= 0) ks
    | Less, _ -> compare_chain (fun c -> c < 0) ks
    | GreaterEqual, _ -> compare_chain (fun c -> c >= 0) ks
    | Greater, _ -> compare_chain (fun c -> c > 0) ks
    | Bits _, _ -> Option.bind (words ks) (bits_truth operator)
    | IsInteger, [a] ->
        Option.map (fun q ->
            Graded_rational.equal (Graded_rational.from_integer (Graded_rational.floor q)) q)
          (rational a)
    | Divisible n, [a] ->
        Option.map (fun q ->
            Graded_rational.equal_integer Graded_rational.zero_integer
              (Graded_rational.euclidean_remainder_integer (Graded_rational.numerator q)
                 (Graded_rational.integer_of_natural n))) (rational a)
    | Select, _ ->
        Option.bind (value k) (fun (v : Value.value) -> match[@warning "-4"] v with
            | Logical b -> Some b
            | _ -> None)
    | Text Contains, [a; b] ->
        Option.map (function [s; t] -> Strings.index_of s t 0 >= 0 | _ -> false) (texts [a; b])
    | Text PrefixOf, [a; b] ->
        Option.map (function [s; t] -> Strings.occurs t s 0 | _ -> false) (texts [a; b])
    | Text SuffixOf, [a; b] ->
        Option.map (function
            | [s; t] -> Strings.occurs t s (Array.length t - Array.length s)
            | _ -> false) (texts [a; b])
    | Text LessThan, [a; b] ->
        Option.map (function [s; t] -> Strings.compare s t < 0 | _ -> false) (texts [a; b])
    | Text LessEqual, [a; b] ->
        Option.map (function [s; t] -> Strings.compare s t <= 0 | _ -> false) (texts [a; b])
    | Text IsDigit, [a] ->
        Option.map (fun s -> Array.length s = 1 && Strings.digit s.(0)) (text a)
    | Text Member, [a; r] ->
        (match text a with
         | Some w -> (match language w r with
             | Some m -> Some m.(0).(Array.length w)
             | None -> leaf k)
         | None -> None)
    | Tester c, [a] ->
        Option.bind (value a) (fun (v : Value.value) -> match[@warning "-4"] v with
            | Construction (d, _) -> Some (Graded_rational.equal_natural c d)
            | _ -> None)
    | Selector _, [_] ->
        Option.bind (value k) (fun (v : Value.value) -> match[@warning "-4"] v with
            | Logical b -> Some b
            | _ -> None)
    | _ -> leaf k
  and compute_value k : Value.value option =
    let ({operator; arguments; sort} : Table.node) = node_of k in
    let ks = List.map small arguments in
    let number f = Option.map (fun q -> (Number q : Value.value)) f in
    match[@warning "-4"] operator, ks, sort with
    | IfThenElse, [c; a; b], _ ->
        Option.bind (truth c) (fun holds -> value (if holds then a else b))
    | Numeral q, _, _ -> Some (Number q)
    | Add, _, _ ->
        number (Option.map (List.fold_left Graded_rational.add Graded_rational.zero) (numbers ks))
    | Multiply, _, _ ->
        number (Option.map (List.fold_left Graded_rational.multiply Graded_rational.one)
                  (numbers ks))
    | Negate, [a], _ ->
        number (Option.bind (numbers [a]) (fun qs -> Option.map Graded_rational.negate
                                               (List.nth_opt qs 0)))
    | Subtract, first :: rest, _ ->
        number (Option.map (fun qs -> match qs with
            | [q] -> Graded_rational.negate q
            | q :: more -> List.fold_left Graded_rational.subtract q more
            | [] -> Graded_rational.zero) (numbers (first :: rest)))
    | ToReal, [a], _ -> value a
    | Divide, _, _ -> quotient k Graded_rational.divide ks
    | IntegerDivide, _, _ -> quotient k (integral Graded_rational.euclidean_quotient_integer) ks
    | Modulo, [_; _], _ -> quotient k (integral Graded_rational.euclidean_remainder_integer) ks
    | Absolute, [a], _ ->
        number (Option.map (fun q -> if Graded_rational.less q Graded_rational.zero
                             then Graded_rational.negate q else q) (rational a))
    | ToInteger, [a], _ ->
        number (Option.map (fun q -> Graded_rational.from_integer (Graded_rational.floor q))
                  (rational a))
    | Bits _, _, BitVector width -> Option.bind (words ks) (bits_value operator (small width))
    | Select, [a; j], _ ->
        Option.bind (value a) (fun array -> Option.bind (value j) (read_array array))
    | Store, [a; i; v], _ ->
        Option.bind (value a) (fun array -> Option.bind (value i) (fun index ->
            Option.map (fun element -> (Update (array, index, element) : Value.value)) (value v)))
    | ConstantArray _, [v], _ ->
        Option.map (fun element -> (Uniform element : Value.value)) (value v)
    | Text (Literal codes), [], _ -> Some (Characters codes : Value.value)
    | Text Concatenate, _, _ -> Option.map (fun ss -> Strings.value (Array.concat ss)) (texts ks)
    | Text Length, [a], _ -> Option.map (fun s -> Strings.number (Array.length s)) (text a)
    | Text At, [a; i], _ ->
        Option.bind (text a) (fun s -> Option.map (fun q ->
            Strings.value (Strings.substring s (Strings.index q) 1)) (rational i))
    | Text Substring, [a; i; n], _ ->
        Option.bind (text a) (fun s -> Option.bind (rational i) (fun i -> Option.map (fun n ->
            Strings.value (Strings.substring s (Strings.index i) (Strings.index n))) (rational n)))
    | Text IndexOf, [a; b; i], _ ->
        Option.bind (texts [a; b]) (function
            | [s; t] ->
                Option.map (fun i -> Strings.number (Strings.index_of s t (Strings.index i)))
                  (rational i)
            | _ -> None)
    | Text Replace, [a; b; c], _ ->
        Option.bind (texts [a; b; c]) (function
            | [s; t; u] -> Some (Strings.value (Strings.replace s t u))
            | _ -> None)
    | Text ReplaceAll, [a; b; c], _ ->
        Option.bind (texts [a; b; c]) (function
            | [s; t; u] -> Some (Strings.value (Strings.replace_all s t u))
            | _ -> None)
    | Text ReplaceRegex, [a; r; c], _ ->
        (match texts [a; c] with
         | Some [s; u] -> (match language s r with
             | Some m -> Some (Strings.value (Strings.replace_regular s m u))
             | None -> from_model k)
         | Some _ | None -> None)
    | Text ReplaceRegexAll, [a; r; c], _ ->
        (match texts [a; c] with
         | Some [s; u] -> (match language s r with
             | Some m -> Some (Strings.value (Strings.replace_regular_all s m u))
             | None -> from_model k)
         | Some _ | None -> None)
    | Text ToCode, [a], _ ->
        Option.map (fun s -> Strings.number (if Array.length s = 1 then s.(0) else -1)) (text a)
    | Text FromCode, [a], _ ->
        Option.map (fun q -> let c = Strings.index q in
                     Strings.value (if c >= 0 && c <= 196607 then [|c|] else [||])) (rational a)
    | Text ToInteger, [a], _ ->
        Option.map (fun s ->
            (Number (Graded_rational.from_integer (Strings.to_integer s)) : Value.value)) (text a)
    | Text FromInteger, [a], _ ->
        Option.map (fun q -> Strings.value (Strings.of_integer (Graded_rational.numerator q)))
          (rational a)
    | Constructor c, _, _ ->
        Option.map (fun fields -> (Construction (c, fields) : Value.value))
          (all (List.map value ks))
    | Selector s, [a], _ ->
        Option.bind (value a) (fun (v : Value.value) ->
            match[@warning "-4"] v, Hashtbl.find_opt selectors (small s) with
            | Construction (c, fields), Some (constructor, position) ->
                if small c = constructor then List.nth_opt fields position else from_model k
            | _ -> None)
    | _, _, Boolean -> Option.map (fun b -> (Logical b : Value.value)) (truth k)
    | _ -> from_model k in
  let results = List.map truth formulas in
  (* The value of a node at its sort, as the model's entries write it. *)
  let entry_value k =
    match[@warning "-4"] (node_of k).sort, value k with
    | Boolean, Some (Logical b) -> Some (Model.Truth b)
    | Integer, Some (Number q) -> Some (Model.Integer (Graded_rational.numerator q))
    | Real, Some (Number q) ->
        Some (Model.Real (Graded_rational.numerator q,
                          Graded_rational.integer_of_natural (Graded_rational.denominator q)))
    | BitVector width, Some (Word (_, bits)) ->
        Some (Model.Word (small width, Graded_rational.integer_of_natural bits))
    | Uninterpreted sort, Some (Element element) -> Some (Model.Element (small sort, small element))
    | _ -> None in
  let constant_names = names problem.constant_names
  and function_names = names problem.function_names in
  (* The entries of the declared symbols the terms apply, each application
     once; none when a value has no entry form. *)
  let entries =
    let seen = Hashtbl.create 64 in
    let entry k =
      let ({operator; arguments; _} : Table.node) = node_of k in
      let named names index =
        if index < Array.length names then
          match all (List.map (fun a -> entry_value (small a)) arguments), entry_value k with
          | Some arguments, Some result ->
              let symbol = names.(index) in
              if Hashtbl.mem seen (symbol, arguments) then Some []
              else (Hashtbl.replace seen (symbol, arguments) ();
                    Some [{Model.symbol; arguments; result}])
          | _ -> None
        else None in
      match[@warning "-4"] operator with
      | Constant c -> named constant_names (small c)
      | Function f -> named function_names (small f)
      | _ -> Some [] in
    Option.map List.concat (all (List.init (small (Table.size table)) entry)) in
  (* Function congruence: one value for each function and argument values. *)
  let applications = Hashtbl.create 256 in
  let conflicts = ref 0 in
  let size = small (Table.size table) in
  for k = 0 to size - 1 do
    match[@warning "-4"] (node_of k).operator with
    | Function f ->
        (match all (List.map (fun a -> value (small a)) (node_of k).arguments), value k with
         | Some arguments, Some result ->
             let key = (small f, arguments) in
             (match Hashtbl.find_opt applications key with
              | Some earlier when not (same_value earlier result) -> incr conflicts
              | Some _ -> ()
              | None -> Hashtbl.replace applications key result)
         | _ -> ())
    | _ -> ()
  done;
  { violations = List.length (List.filter (( = ) (Some false)) results) + !conflicts;
    unchecked = List.length (List.filter Option.is_none results);
    leaves = !leaves;
    unvalued = List.sort compare (List.of_seq (Hashtbl.to_seq unvalued));
    entries }

let model_fields check =
  let verdict =
    if check.violations > 0 then "failed"
    else if check.unchecked > 0 then "unchecked"
    else if check.leaves > 0 then "partial"
    else "passed" in
  ["model_check", Json.String verdict; "model_violations", Json.integer check.violations;
   "model_unchecked", Json.integer check.unchecked; "model_leaves", Json.integer check.leaves]
  @ (match check.unvalued with
      | [] -> []
      | names -> ["model_unvalued",
                  Json.Object (List.map (fun (name, count) -> name, Json.integer count) names)])

(* The SMT-LIB literal of a value at a sort, for checking a model outside
   the engine: a truth value, an integer, a rational, a bit-vector, or a
   string, whose characters outside printable ASCII, and the backslash, are
   written as escapes and whose quote is doubled. Other values have none. *)
let literal_of (sort : Generated.Logic.SMT.Terms.Sort.sort) (value : Value.value) =
  match[@warning "-4"] sort, value with
  | Boolean, Logical b -> Some (if b then "true" else "false")
  | (Integer | Real), Number q ->
      let numerator = Graded_rational.numerator q in
      let magnitude = Graded_rational.integer_decimal (Z.abs numerator) in
      let denominator = Graded_rational.natural_decimal (Graded_rational.denominator q) in
      let body = match[@warning "-4"] sort, denominator with
        | Integer, "1" -> magnitude
        | _, "1" -> magnitude ^ ".0"
        | _ -> Printf.sprintf "(/ %s.0 %s.0)" magnitude denominator in
      Some (if Z.sign numerator < 0 then Printf.sprintf "(- %s)" body else body)
  | BitVector width, Word (_, bits) ->
      let bits = Graded_rational.integer_of_natural bits in
      Some ("#b" ^ String.init (small width) (fun i ->
          if Z.testbit bits (small width - 1 - i) then '1' else '0'))
  | String, Characters codes ->
      let buffer = Buffer.create 16 in
      Buffer.add_char buffer '"';
      List.iter (fun code -> match small code with
          | 34 -> Buffer.add_string buffer "\"\""
          | c when c >= 32 && c <= 126 && c <> 92 -> Buffer.add_char buffer (Char.chr c)
          | c -> Buffer.add_string buffer (Printf.sprintf "\\u{%x}" c)) codes;
      Buffer.add_char buffer '"';
      Some (Buffer.contents buffer)
  | _ -> None

(* The values that the model of an outcome gives the declared constants of
   a problem, by name, as SMT-LIB literals; a constant whose value has no
   literal is left out. *)
let constant_values (problem : Elaboration.problem) outcome =
  let table = problem.terms in
  let names = names problem.constant_names in
  List.filter_map (fun k ->
      let node = Graded_rational.natural_of_small k in
      let ({operator; sort; _} : Table.node) = Table.node_at table node in
      match[@warning "-4"] operator with
      | Constant c when small c < Array.length names ->
          Option.bind (Core.Solver.model_value outcome node)
            (fun value -> Option.map (fun literal -> names.(small c), Json.String literal)
                (literal_of sort value))
      | _ -> None) (List.init (small (Table.size table)) Fun.id)

let reason_text (reason : Certificate.reason) = match reason with
  | Budget budget -> Printf.sprintf "budget %d" (small budget)
  | Unsupported fragment ->
      Printf.sprintf "no theory of the engine supports the problem's fragment %d" (small fragment)
  | Incomplete -> "incomplete"

let status_text (status : Generated.status) = match status with
  | Satisfiable -> Some "sat"
  | Unsatisfiable -> Some "unsat"
  | Undetermined | Unstated -> None

(* The answer, declared status, logic and fields of a solved script, from
   the outcome its last query claims, and the problem and certificate of a
   refutation, which the independent checker judges once solving ends. *)
let summary ~models (answer : Solve.script_answer) =
  let problem = answer.answered_problem in
  let count = List.length problem.queries in
  let last =
    if count = 0 then None
    else Responses.answered_query answer (Graded_rational.natural_of_small (count - 1)) in
  let logic = match text_of problem.logic with "" -> None | logic -> Some logic in
  let counts = ["queries", Json.integer count;
                "nodes", Json.integer (small (Table.size problem.terms))] in
  match last with
  | None -> Unknown "the script has no query", None, logic, counts, None, None
  | Some ((query : Elaboration.check_query), outcome) ->
      let counts = counts @ ["assertions", Json.integer (List.length query.query_assertions);
                             "facts", Json.integer (List.length query.query_facts)] in
      let answer, details, refutation, model = match (outcome : (_, _) Certificate.outcome) with
        | Refuted certificate ->
            Unsat None, ["certificate", certificate_statistics certificate],
            Some (Smt_independent.problem problem query, certificate), None
        | Model _ ->
            let formulas = List.map small (query.query_assertions @
                                           List.map fst query.query_assumptions) in
            let check = check_model problem formulas outcome in
            let values = if models then ["model", Json.Object (constant_values problem outcome)]
              else [] in
            let answer =
              if check.violations > 0 then Invalid_model
              else if check.unchecked > 0 then Sat (Unchecked check.unchecked)
              else if check.leaves > 0 then Sat (Partial check.leaves)
              else Sat Passed in
            answer, model_fields check @ values, None,
            (if answer = Sat Passed then check.entries else None)
        | Unknown reason ->
            let reason = reason_text reason in
            Unknown reason, ["unknown_reason", Json.String reason], None, None in
      answer, status_text query.query_status, logic, counts @ details, refutation, model

let independent_limit = 60.

(* The refutation, which the engine's own checker accepted, judged again by
   the checker exported on its own, after solving and outside its deadline,
   within [independent_limit] seconds of the process's processor time: the
   answer, a refused one being an invalid refutation, and the fields of the
   verdict. A timeout or out-of-date exports judge nothing, and the answer
   says so. *)
let audit (problem, certificate) =
  let number value = Json.Number (Printf.sprintf "%.6g" value) in
  let judged, _, seconds = monitored ~clock:Sys.time ~deadline:(Sys.time () +. independent_limit)
      (fun () -> Smt_independent.check problem certificate) in
  match judged with
  | None ->
      Unsat (Some (Printf.sprintf "the independent certificate checker did not finish within %g s of \
                                   processor time" independent_limit)),
      ["independent", Json.String "timeout"; "independent_seconds", number seconds]
  | Some judged ->
      (match judged.verdict with
       | Accepted -> Unsat None
       | Stale reason -> Unsat (Some ("the independent certificate checker did not run: " ^ reason))
       | Refused -> Invalid_refutation "the independent certificate checker refuses it"
       | Failed reason -> Invalid_refutation ("the independent certificate checker cannot read it: " ^ reason)),
      ["independent", Json.String (Smt_independent.verdict_text judged.verdict);
       "independent_seconds", number seconds;
       "independent_transfer_seconds", number judged.transfer_seconds]
      @ (match judged.verdict with
          | Failed reason | Stale reason -> ["independent_reason", Json.String reason]
          | Accepted | Refused -> [])

let run ?clock ?eager_blasting ?solve_equations ?(models = false) ~steps ~deadline text =
  let defaults = Engine.script_defaults in
  let eager_blasting = Option.value eager_blasting ~default:defaults.eager_blasting in
  let solve_equations = Option.value solve_equations ~default:defaults.solve_equations in
  let limits = {defaults with steps = Graded_rational.natural_of_small steps; eager_blasting;
                              solve_equations} in
  (* The generated code charges the work hook at its loop heads, so even
     building the byte string runs inside the monitored scope. *)
  let result, ticks, seconds = monitored ?clock ~deadline (fun () ->
      let bytes = bytes_of text in
      match Solve.solve_script bytes limits with
      | Inr answer -> Ok (summary ~models answer)
      | Inl error -> Error (error, text_of (Responses.elaboration_error_text bytes error))) in
  match result with
  | Some (Ok (answer, expected, logic, fields, refutation, model)) ->
      let answer, audited = match refutation with
        | Some refutation -> audit refutation
        | None -> answer, [] in
      {answer; expected; logic; seconds; ticks; fields = fields @ audited; model}
  | Some (Error (error, message)) ->
      let name, offset = error_name error in
      let offset = match offset with
        | Some offset -> ["offset", Json.integer (small offset)]
        | None -> [] in
      let reason = String.trim message in
      {answer = Unsupported reason; expected = None; logic = None; seconds; ticks;
       fields = ["error", Json.String name; "reason", Json.String reason] @ offset;
       model = None}
  | None -> {answer = Timeout; expected = None; logic = None; seconds; ticks; fields = []; model = None}
