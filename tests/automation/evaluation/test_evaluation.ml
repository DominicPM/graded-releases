(* The evaluate method where the library does not take it: goals it only
   rewrites, laws it must leave alone, and what it refuses.  Closed numeral
   arithmetic over ℕ, ℤ, ℚ and the numeric classes is evaluated throughout
   the library, which checking the Standard library covers. *)

open Graded
open Check

(* The words, as a theory of instruction decoding imports them, without the
   algebra their ring laws are proved from: [Algebra.Monoid],
   [Algebra.Group.Basic] and [Algebra.Semiring] are in its ancestry, but no
   import makes them visible. *)


module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Field.Basic"; "Algebra.Field.Ordered"; "Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.Numeral";
     "Algebra.OrderedSemiring"; "Algebra.Repetition"; "Algebra.Ring.Absolute"; "Algebra.Ring.Basic";
     "Algebra.Ring.Ordered"; "Algebra.Semiring";
     "Arithmetic.Integer.Basic"; "Arithmetic.Integer.Cast"; "Arithmetic.Integer.Division"; "Arithmetic.Integer.Equality";
     "Arithmetic.Integer.Order";
     "Arithmetic.Natural.Addition";
     "Arithmetic.Natural.Algebra"; "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Bit"; "Arithmetic.Natural.Bitwise";
     "Arithmetic.Natural.Comparison"; "Arithmetic.Natural.Division";
     "Arithmetic.Natural.Modulus"; "Arithmetic.Natural.Subtraction";
     "Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order"; "Combinatorics.Factorial"; "Data.Boolean.Basic";
     "Data.Boolean.Bitwise"; "Data.Nat.Equality"; "Data.Word.Bitwise"; "Data.Word.Order"; "Data.Word.Resize"; "Data.Word.Ring";
     "Data.Word.Type";
     "Foundations.DecidableEquality"; "Order.Linear"; "Sets.Finite.Dimension";
     "Sets.Set.Basic"; "Function.Basic"] end)

let theory = Fixture.theory

(* Register the remaining laws for evaluation at this fixture. The natural
   digit-splitting laws already arrive with Arithmetic.Natural.Bitwise. *)
let bit_laws = {|theory BitLaws where

open import Arithmetic.Natural.Basic
open import Arithmetic.Natural.Bit
open import Arithmetic.Natural.Bitwise
open import Arithmetic.Natural.Division
open import Arithmetic.Natural.Modulus
open import Data.Boolean.Basic
open import Data.Boolean.Bitwise

declare Arithmetic.Natural.Bitwise.bitwise_and_zero [algebra]
declare Arithmetic.Natural.Bitwise.zero_bitwise_and [algebra]
declare Arithmetic.Natural.Bitwise.zero_bitwise_xor [algebra]
declare Arithmetic.Natural.Bitwise.shift_left_eq [algebra]
declare Arithmetic.Natural.Bitwise.shift_right_eq [algebra]
declare Data.Word.Bitwise.unsigned_and [algebra]
declare Data.Word.Bitwise.unsigned_or [algebra]
declare Data.Word.Bitwise.unsigned_xor [algebra]
declare Data.Word.Bitwise.unsigned_not [algebra]
declare Data.Word.Bitwise.unsigned_shift_left [algebra]
declare Data.Word.Bitwise.unsigned_shift_right [algebra]
declare Data.Word.Resize.unsigned_subrange [algebra]
declare Data.Word.Ring.unsigned_numeral [algebra]
declare Data.Word.Ring.unsigned_zero [algebra]
declare Data.Word.Type.unsigned_injective [algebra]
|}

let bit_theory =
  let document = success (parse_theory (Source.make ~uri:"memory:///BitLaws.grd" ~version:0 bit_laws)) in
  match Theory_document.check (Theory.import ~name:document.name theory []) document with
  | Ok checked -> checked.theory
  | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)

let bit_header = {|open Arithmetic.Natural.Basic
open Arithmetic.Natural.Bitwise
open Sets.Finite.Dimension
open Data.Word.Type
open Sets.Set.Basic
notation type width_numerals : n:numeral at 1001 = binary unit double double_successor n
|}

let check_bits ?(steps = Search_control.default.max_steps) body =
  let source = Source.make ~uri:"memory:///BitExamples.grd" ~version:0
      ("theory BitExamples where\n" ^ bit_header ^ body ^ "\n") in
  let document = success (parse_theory source) in
  let control = Search_control.start { Search_control.default with max_steps = steps } in
  Theory_document.check ~options:{Theory_document.default_check_options with control = Some control} (Theory.import ~name:document.name bit_theory []) document

let header = {|open Function.Basic
open Algebra.Field.Basic
open Algebra.Field.Ordered
open Algebra.Repetition
open Algebra.Ring.Basic
open Arithmetic.Integer.Basic
open Arithmetic.Integer.Cast
open Arithmetic.Integer.Order
open Arithmetic.Natural.Basic
open Arithmetic.Natural.Division
open Arithmetic.Natural.Subtraction
open Arithmetic.Rational.Basic
open Combinatorics.Factorial
|}

(* A theory of the given lemmas over the fixture. *)
let check_lemmas body = check_document theory ("theory EvaluationExamples where\n" ^ header ^ body ^ "\n")

let proves name body = check_ok name (check_lemmas body)

let refuses name ~message body =
  match check_lemmas body with
  | Error (diagnostic : Diagnostic.t) ->
      check (name ^ ": " ^ (Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message)
        ((Diagnostic.code_name diagnostic.code) = "proof.failed" && String.starts_with ~prefix:message diagnostic.message)
  | Ok _ -> check (name ^ " (accepted)") false

let () =
  run "a law the library lacks leaves its term alone" (fun () ->
      (* [shift] preserves numerals but has no law at a negation, so a
         shifted negative number is not evaluated; the rest of the goal
         still is. *)
      proves "partial" {|def shift : ℤ → ℤ where shift x = x
lemma at_zero [simp]:
  shows shift 0 = 0
by (simp add: shift.def)
lemma keeps_numerals [simp]:
  shows shift (numeral k) = numeral k
by (simp add: shift.def)
lemma unevaluated:
  shows shift (-3) + (2 + 3) = shift (-3) + 5
by evaluate|});
  run "registered definitions compose through lets and recursion" (fun () ->
      proves "closed registered computations" {|declare let_apply [algebra]
def twice : ℕ → ℕ where
  twice n = n + n
declare twice.def [algebra]
lemma no_progress [algebra]:
  shows twice n = twice n
by simp
def square_twice : ℕ → ℕ where
  square_twice n = (let doubled = twice n in doubled ⋅ doubled)
declare square_twice.def [algebra]
fun sum_squares : ℕ → ℕ where
  sum_squares Zero = 0 |
  sum_squares (Suc n) = sum_squares n + square_twice n
lemma computed:
  shows sum_squares 4 = 56
by evaluate|};
      refuses "a false registered computation" ~message:"evaluate: the goal evaluates to false" {|def twice : ℕ → ℕ where
  twice n = n + n
declare twice.def [algebra]
lemma wrong:
  shows twice 4 = 9
by evaluate|};
      refuses "registered definitions are not unfolded on symbolic inputs" ~message:"evaluate: nothing here evaluates" {|def twice : ℕ → ℕ where
  twice n = n + n
declare twice.def [algebra]
lemma symbolic:
  shows twice n = n + n
by evaluate|});
  run "a registered definition stuck on an unregistered one names the one that blocks it" (fun () ->
      (* [outer] unfolds, and its right side applies [inner], which is a
         definition no law computes: the refusal is for [inner]. Registered
         too, it computes. *)
      let definitions = {|def inner : ℕ → ℕ where
  inner n = n + n
def outer : ℕ → ℕ where
  outer n = inner n + 1
declare outer.def [algebra]
|} in
      refuses "the blocking definition is named"
        ~message:"evaluate: nothing here evaluates; inner is a definition, which evaluation leaves opaque unless its \
                  equation is registered as an algebra law, as `declare inner.def [algebra]` registers it"
        (definitions ^ {|lemma stuck:
  shows outer 4 = 9
by evaluate|});
      proves "registered as well, it computes" (definitions ^ {|declare inner.def [algebra]
lemma computed:
  shows outer 4 = 9
by evaluate|}));
  run "registered computation equations retain their proof boundary" (fun () ->
      (* [hidden] is characterised only together with excluded middle, so
         every law about it is genuinely classical. *)
      let definitions = {|lemma (at grade C) excluded:
  shows ∀p : prop. p ∨ ¬p
by blast
specification hidden : ℕ → ℕ where hidden n = n + 1 ∧ (∀p : prop. p ∨ ¬p) grade C
  using excluded by (unique; auto; witness (λn : ℕ. n + 1); auto)
lemma (at grade C) computed_hidden [algebra]:
  shows hidden n = n + 1
by (simp add: hidden.spec)
|} in
      proves "the registered equation is available at its grade" (definitions ^ {|lemma (at grade C) computed:
  shows hidden 4 = 5
by evaluate|});
      refuses "a stronger registered equation remains unavailable" ~message:"evaluate: nothing here evaluates" (definitions ^ {|lemma opaque:
  shows hidden 4 = 5
by evaluate|}));
  run "computation equations match rigid constructor arguments" (fun () ->
      proves "constructor dispatch" {|open Data.Boolean.Basic
fun code : bool → ℕ where
  code False = 3 |
  code True = 7
lemma computed:
  shows code False + code True = 10
by evaluate|};
      refuses "a mismatched constructor equation is not selected" ~message:"evaluate: the goal evaluates to false" {|open Data.Boolean.Basic
fun code : bool → ℕ where
  code False = 3 |
  code True = 7
lemma wrong:
  shows code False = 7
by evaluate|});
  run "registered computations match class dictionaries" (fun () ->
      check_ok "conversion of zero into a word" (check_bits {|lemma zero_conversion:
  shows (from_natural 0 : word 8) = 0
by evaluate|});
      check_ok "unsigned numeral readback" (check_bits {|lemma readback:
  shows unsigned (129 : word 8) = 129
by evaluate|});
      check_ok "a polymorphic registered word function" (check_bits {|def double_word : dimension α ⇒ word α → word α where
  double_word value = value + value
declare double_word.def [algebra]
lemma computed:
  shows double_word (129 : word 8) = 2
by evaluate|}));
  run "a computation evaluates the arguments its patterns inspect" (fun () ->
      (* The pair's value is [(5, 3)]: its natural meets the patterns [Zero]
         and [Suc n] within the pair as an argument of its own would. *)
      proves "a natural within a pair meets a constructor pattern" {|open Algebra.Monoid
def shifted : ℤ × ℕ → ℤ where
  shifted p = fst p + of_nat (snd p)
lemma shifted_zero [algebra]:
  shows shifted (a, Zero) = a
by (simp add: shifted.def additive_monoid.right_zero)
lemma shifted_successor [algebra]:
  shows shifted (a, Suc n) = shifted (a, n) + 1
by (simp add: shifted.def of_nat_suc additive_monoid.assoc)
lemma computed:
  shows shifted (5, 3) = 8
by evaluate|};
      check_ok "a word argument is a numeral when a pattern reads it" (check_bits {|lemma readback:
  shows unsigned ((3 : word 8) ⋅ 50) = 150
by evaluate|});
      proves "a Boolean test selects the branch of a conditional" {|open Data.Boolean.Basic
open Data.Nat.Equality
open Foundations.DecidableEquality
def signal : ℕ → ℤ where
  signal n = if n == 3 then -1 else 1
declare signal.def [algebra]
lemma computed:
  shows signal 3 + 2 ⋅ signal 7 = 1
by evaluate|};
      (* The branch not taken is never evaluated: evaluated eagerly, the
         recursive call in it would recur past zero without end. *)
      proves "a recursion through a conditional ends, at the integers" {|open Data.Boolean.Basic
open Data.Nat.Equality
open Foundations.DecidableEquality
def count : ℕ → ℤ where
  count n = of_nat n
lemma count_step [algebra]:
  shows count n = if n == 0 then 0 else count (n - 1) + 1
by (cases n; simp add: count.def of_nat_suc)
lemma computed:
  shows count 3 = 3
by evaluate|};
      check_ok "a recursion through a conditional ends, at the words" (check_bits {|open Arithmetic.Natural.Subtraction
open Data.Boolean.Basic
open Data.Nat.Equality
open Data.Word.Ring
open Foundations.DecidableEquality
def tally : ℕ → word 8 where
  tally n = from_natural n
lemma tally_step [algebra]:
  shows tally n = if n == 0 then 0 else tally (n - 1) + 1
proof (cases n)
  case Zero
  show ?thesis
    by (simp add: tally.def Zero)
next
  case (Suc m)
  have sum: (from_natural m : word 8) + from_natural (Suc Zero) = from_natural (m + Suc Zero)
    by (rule from_natural_add)
  show ?thesis
    using sum
    by (simp add: tally.def Suc)
qed
lemma computed:
  shows tally 3 = 3
by evaluate|});
      proves "a branch not taken may not evaluate" {|open Data.Boolean.Basic
open Data.Nat.Equality
open Foundations.DecidableEquality
def hidden : ℕ → ℕ where
  hidden n = n
lemma computed:
  shows (if (3 : ℕ) == 3 then 5 else hidden 0) + 1 = 6
by evaluate|});
  (* A structure over a carrier and a datatype of results are no carriers:
     their values are constructors applied to values, and a selector, a
     case analysis or a conditional of one is a call of an eliminator. *)
  let data = {|open Data.Boolean.Basic
open Data.Nat.Equality
open Foundations.DecidableEquality
structure cell =
  contents : ℕ
data outcome = Rounded ℕ bool
def double_cell : cell → cell where
  double_cell c = mk_cell (contents c + contents c)
declare double_cell.def [algebra]
def halve : ℕ → outcome where
  halve n = Rounded (n div 2) (n mod 2 == 1)
declare halve.def [algebra]
|} in
  run "unequal constructor values are refused" (fun () ->
      refuses "a constructor's arguments that differ" ~message:"evaluate: the goal evaluates to false" (data ^ {|lemma wrong:
  shows halve 7 = Rounded 3 False
by evaluate|});
      refuses "a structure of another value" ~message:"evaluate: the goal evaluates to false" (data ^ {|lemma wrong:
  shows double_cell (mk_cell 3) = mk_cell 7
by evaluate|}));
  run "a false test is refused" (fun () ->
      refuses "a Boolean verdict that differs" ~message:"evaluate: the goal evaluates to false" {|open Data.Boolean.Basic
open Order.Linear
lemma wrong:
  shows ((5 : ℤ) <? 3) = True
by evaluate|});
  run "cyclic registered computations are refused" (fun () ->
      refuses "an indirect cycle" ~message:"evaluate: nothing here evaluates" {|def first : ℕ → ℕ where
  first n = n
def second : ℕ → ℕ where
  second n = n
lemma to_second [algebra]:
  shows first n = second n
by (simp only: first.def second.def)
lemma to_first [algebra]:
  shows second n = first n
by (simp only: first.def second.def)
lemma opaque:
  shows first 4 = 4
by evaluate|});
  run "a cast is known by its laws, whatever they are named" (fun () ->
      (* [shift]'s laws are not registered, so it is no cast. *)
      refuses "laws that are not registered" ~message:"evaluate: nothing here evaluates" {|def shift : ℤ → ℤ where shift x = x
lemma shift_zero:
  shows shift 0 = 0
by (simp add: shift.def)
lemma shift_numeral:
  shows shift (numeral k) = numeral k
by (simp add: shift.def)
lemma unevaluated:
  shows shift 5 = 5
by evaluate|});
  (* [shift] preserves numerals, but its registered numeral law is proved
     only classically, by a case split on excluded middle itself. A
     classically specified operation would make even the term left alone at
     I classical, so here the classical dependency belongs to the law's
     proof. *)
  let classical_shift = {|def shift : ℤ → ℤ where shift x = x
lemma shift_zero [simp]:
  shows shift 0 = 0
by (simp add: shift.def)
lemma (at grade C) shift_numeral [simp]:
  shows shift (numeral k) = numeral k
by (cases ∀p : prop. p ∨ ¬p; simp add: shift.def)
|} in
  run "a law above the goal's bound is not used" (fun () ->
      proves "the law is used where the bound allows it" (classical_shift ^ {|lemma (at grade C) evaluated:
  shows shift 5 = 5
by evaluate|});
      proves "and below it the term is left alone" (classical_shift ^ {|lemma unevaluated:
  shows shift 5 + (2 + 3) = shift 5 + 5
by evaluate|});
      refuses "leaving nothing to evaluate" ~message:"evaluate: nothing here evaluates" (classical_shift ^ {|lemma World.intuitionistic:
  shows shift 5 = 5
by evaluate|}));
  run "refusals" (fun () ->
      refuses "a wrong factorial" ~message:"evaluate: the goal evaluates to false" {|lemma twenty:
  shows 20! = 2432902008176640001
by evaluate|};
      refuses "a false goal is refused" ~message:"evaluate: the goal evaluates to false" {|lemma wrong:
  shows (2 : ℕ) + 2 = 5
by evaluate|};
      refuses "nothing to evaluate" ~message:"evaluate: nothing here evaluates" {|lemma symbolic:
  fixes n : ℕ
  shows n = n
by evaluate|});
  run "an assumed characteristic is ring's to read, not evaluate's" (fun () ->
      (* [ring] proves the goal under its assumptions, and reads a modulus
         from an assumption [m • 1 = 0] as from a registered law; [evaluate]
         gives a closed term's value in the theory, the same whatever the
         goal assumes, so it reads registered laws alone. *)
      proves "ring reads the assumption" {|lemma wrapped:
  assumes h: 3 • (1 : ℤ) = 0
    shows (4 : ℤ) = 1
using h by ring|};
      refuses "evaluate does not" ~message:"evaluate: the goal evaluates to false" {|lemma unwrapped:
  assumes h: 3 • (1 : ℤ) = 0
    shows (4 : ℤ) = 1
using h by evaluate|});
  run "a false claim is refused, at the naturals and at the words" (fun () ->
      let refuses name body =
        match check_bits body with
        | Error (diagnostic : Diagnostic.t) ->
            check (name ^ ": " ^ (Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message)
              ((Diagnostic.code_name diagnostic.code) = "proof.failed" && String.starts_with ~prefix:"evaluate: the goal evaluates to false" diagnostic.message)
        | Ok _ -> check (name ^ " (accepted)") false in
      refuses "a conjunction" {|lemma wrong:
  shows (0xF0 AND 0x3C : ℕ) = 0x31
by evaluate|};
      refuses "a shift" {|lemma wrong:
  shows (1 << 3 : ℕ) = 9
by evaluate|};
      refuses "a sum that does not wrap to it" {|lemma wrong:
  shows (255 : word 8) + 1 = 1
by evaluate|};
      refuses "a complement" {|lemma wrong:
  shows NOT (0 : word 8) = 254
by evaluate|};
      refuses "a shift that keeps the digit it drops" {|lemma wrong:
  shows (0x81 << 1 : word 8) = 0x03
by evaluate|});
  run "a subrange of a word literal is evaluated at its own width" (fun () ->
      (* The registered value of a subrange spans two widths, and is had at
         those of the call; the subrange is read back from its value. *)
      check_ok "a field of a literal" (check_bits {|open Data.Word.Resize
lemma fields:
  shows ((0 : word 6)[5 : 5] : word 1) = 0 ∧ ((0x2D : word 6)[3 : 1] : word 3) = 6
by evaluate
lemma value:
  shows unsigned ((0x2D : word 6)[5 : 2] : word 4) = 11
by evaluate|});
      match check_bits {|open Data.Word.Resize
lemma wrong:
  shows ((0x2D : word 6)[3 : 1] : word 3) = 5
by evaluate|} with
      | Error (diagnostic : Diagnostic.t) ->
          check ("a false field: " ^ diagnostic.message)
            (String.starts_with ~prefix:"evaluate: the goal evaluates to false" diagnostic.message)
      | Ok _ -> check "a false field (accepted)" false);
  run "simp decides comparisons of natural literals without writing them in successors" (fun () ->
      match check_lemmas {|lemma wrong:
  shows (1114112 : ℕ) ≤ 97
by simp|} with
      | Error (diagnostic : Diagnostic.t) ->
          check ("a false comparison: " ^ (Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message) ((Diagnostic.code_name diagnostic.code) = "proof.incomplete")
      | Ok _ -> check "a false comparison (accepted)" false);
  run "a product by a power of two shifts digits" (fun () ->
      (* A product by a power of two of 201 digits costs a digit equation
         for each of its digits, not an addition of it for each one digit of
         the shorter factor: a fraction of the product of the same factor by
         a number of 201 digits, a hundred of them ones. *)
      let work name body =
        let result, used = Work_budget.measured (fun () -> check_lemmas body) in
        check_ok name result;
        used in
      let shifted = work "by a power of two" {|lemma shifted:
  shows (0xbbbbbbbbbb : ℕ) ⋅ 0x100000000000000000000000000000000000000000000000000
    = 0xbbbbbbbbbb00000000000000000000000000000000000000000000000000
by evaluate|} in
      let dense = work "by a dense factor" {|lemma dense:
  shows (0xbbbbbbbbbb : ℕ) ⋅ 0x166666666666666666666666666666666666666666666666666
    = 0x106d3a06d38ffffffffffffffffffffffffffffffffffffffffb4e81b4e82
by evaluate|} in
      check (Printf.sprintf "a power of two multiplies by shifting (%d against %d)" shifted dense) (3 * shifted < dense));
  run "a bit operation costs the steps of its terms, not of its digits or its laws" (fun () ->
      (* The digit split is work, charged as the kernel's inferences are, and
         the laws it uses are proved on a count of their own, so a check
         spends the same steps whether it proves them or finds them proved. *)
      match check_bits ~steps:30 {|lemma wide:
  shows (0x123456789ABCDEF0 AND 0x0FEDCBA987654321 : ℕ) = 0x224422882244220
by evaluate|} with
      | outcome -> check_ok "the bitwise conjunction of two 64-bit numerals evaluates within 30 steps" outcome);
  run "expanding registered equations is charged to the budget" (fun () ->
      match check_bits ~steps:200 {|def constant : ℕ → ℕ where
  constant n = 0
lemma expand [algebra]:
  shows constant n = constant (Suc n)
by (simp only: constant.def)
lemma unbounded:
  shows constant 1 = 0
by evaluate|} with
      | Error (diagnostic : Diagnostic.t) ->
          check ("registered computation budget: " ^ (Diagnostic.code_name diagnostic.code))
            ((Diagnostic.code_name diagnostic.code) = "proof.resource" && diagnostic.exhausted)
      | Ok _ -> check "registered computation budget (accepted)" false);
  run "a decimal is written as the value it denotes and read back" (fun () ->
      let control = Search_control.start Search_control.default in
      let algebra = Theory.algebra theory ~control ~show:(fun _ -> "term") in
      let numerals = Option.get (Evaluation.numerals algebra (Tactics.mk_goal ~bound:World.choice Syntax.truth_term)) in
      let named name = Kernel.make_type (Theory.signature theory) (name, []) in
      let natural = Syntax.nat_type and integer = named "Arithmetic.Integer.Basic.int"
      and rational = named "Arithmetic.Rational.Basic.rat" in
      List.iter (fun (ty, decimal, expected) ->
          match Evaluation.numeral_term numerals ty decimal with
          | None -> check (decimal ^ " is written") false
          | Some term ->
              check (decimal ^ " reads back as " ^ expected) (Evaluation.numeral_decimal numerals term = Some expected);
              check (decimal ^ " is written as its value") (match Evaluation.numeral_value numerals term with
                | Some proof -> Kernel.alpha_equal (Syntax.right_side (Kernel.conclusion proof)) term
                | None -> false))
        [natural, "0", "0"; natural, "1", "1"; natural, "0123456789012345678901234567890", "123456789012345678901234567890";
         integer, "-7", "-7"; integer, "-1", "-1"; integer, "0", "0"; rational, "-6/4", "-3/2"; rational, "1/3", "1/3";
         rational, "-1/3", "-1/3"; rational, "10/2", "5"; rational, "-0/9", "0"];
      List.iter (fun (ty, decimal) -> check (decimal ^ " denotes no value") (Evaluation.numeral_term numerals ty decimal = None))
        [natural, "-1"; natural, ""; integer, "1/2"; rational, "1/0"; rational, "1/-2"; rational, "x"]);
  run "a Boolean test is decided by its laws once specialised to its head" (fun () ->
      (* The laws [x == x], [x ≠ y ⇒ (x == y) = False], [x ≤ y ⇒ (x ≤? y) =
         True] and [¬x ≤ y ⇒ (x ≤? y) = False], each met twice at its head
         and carrier, so that the second use is the law specialised at the
         first: every verdict is the closed constructive equation of the
         test with its value. *)
      let tests = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "BooleanTests" {|theory BooleanTests where
open import Algebra.Group.Basic
open import Algebra.Monoid
open import Algebra.Numeral
open import Algebra.OrderedSemiring
open import Algebra.Ring.Basic
open import Algebra.Ring.Ordered
open import Algebra.Semiring
open import Arithmetic.Integer.Basic
open import Arithmetic.Integer.Equality
open import Arithmetic.Integer.Order
open import Arithmetic.Natural.Algebra
open import Arithmetic.Natural.Basic
open import Arithmetic.Natural.Comparison
open import Arithmetic.Natural.Decision
open import Data.Nat.Equality
open import Foundations.DecidableEquality
open import Order.Linear
|} in
      let theory = tests.theory in
      let control = Search_control.start Search_control.default in
      let algebra = Theory.algebra theory ~control ~show:(fun _ -> "term") in
      let numerals = Option.get (Evaluation.numerals algebra (Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term)) in
      List.iter (fun (test, value) ->
          let statement = Syntax.make_equation (Theory.parse_term theory test,
                                                Kernel.make_constant (Theory.signature theory) ("Data.Boolean.Basic." ^ value, [])) in
          check (test ^ " is " ^ value) (match Evaluation.numeral_value numerals (Syntax.left_side statement) with
            | Some verdict ->
                closed_constructive verdict && Kernel.Signature.admits algebra.signature verdict
                && Kernel.alpha_equal (Kernel.conclusion verdict) statement
            | None -> false))
        ["(7 : ℕ) == 7", "True"; "(12 : ℕ) == 12", "True"; "(3 : ℕ) == 5", "False"; "(9 : ℕ) == 4", "False";
         "(3 : ℕ) ≤? 5", "True"; "(6 : ℕ) ≤? 6", "True"; "(5 : ℕ) ≤? 3", "False"; "(11 : ℕ) ≤? 2", "False";
         "(-4 : ℤ) == -4", "True"; "(4 : ℤ) == -4", "False"; "(-7 : ℤ) ≤? -2", "True"; "(-2 : ℤ) ≤? -7", "False";
         "(0 : ℤ) ≤? 0", "True"; "(3 : ℤ) ≤? -3", "False"]);
  run "only constructors are taken apart in an equation of data" (fun () ->
      (* [wrap] is an opaque definition with a simplification rule but no
         registered equation: an equation between its calls is not decided
         by reading [wrap] as a constructor and simplifying at variables. *)
      refuses "an opaque definition" ~message:"evaluate: nothing here evaluates" {|open Data.Boolean.Basic
def wrap : bool → bool where
  wrap b = b
lemma wrap_identity [simp]:
  shows wrap b = b
by (simp add: wrap.def)
lemma opaque_wrap:
  shows wrap (wrap True) = wrap True
by evaluate|});
  run "a constant's own equations are found in the ancestry" (fun () ->
      (* [Data.Boolean.Basic] is in the ancestry of a theory importing only
         [Data.Nat.Equality], but no import makes it visible: the case
         equations of [bool] are not facts of the theory, yet the ancestry
         environment evaluation computes with has them, as a constant's
         equations belong to the constant. *)
      let entry = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "HiddenCases" {|theory HiddenCases where
open import Data.Nat.Equality
def probe : ℕ where
  probe = 0
|} in
      let control = Search_control.start Search_control.default in
      let algebra = Theory.algebra entry.theory ~control ~show:(fun _ -> "term") in
      let cases = "Data.Boolean.Basic.bool.case.simps" in
      check "the case equations are not visible" (algebra.facts cases = []);
      check "the ancestry has the case equations" ((Algebra_laws.with_ancestry algebra).facts cases <> []));
  run "a law under premises applies where its premises evaluate to truth" (fun () ->
      (* A registered law [n < 10 ⇒ code (tag n) = 0] applies at [3] and not
         at [12], where its premise is false. *)
      let conditional = {|open Data.Boolean.Basic
def tag : ℕ → bool where
  tag n = True
def code : bool → ℕ where
  code b = 0
lemma code_tag [algebra]:
  assumes n < 10
  shows code (tag n) = 0
by (simp add: code.def)
|} in
      proves "a premise that holds" (conditional ^ {|lemma small_code:
  shows code (tag 3) + 1 = 1
by evaluate|});
      refuses "a premise that fails" ~message:"evaluate: nothing here evaluates" (conditional ^ {|lemma large_code:
  shows code (tag 12) + 1 = 1
by evaluate|}));
  run "the literal procedures decide only the tests the theory's simpset has laws for" (fun () ->
      (* [Data.List.Enumeration] is in the ancestry here, and no import
         makes it visible. Its rules [[m ..< m] = []] and
         [n ≤ m ⇒ [m ..< n] = []] would make the interval a test that the
         literal procedures decide, writing [[0 ..< 0]] as [Nil] before
         [sum_zero] can rewrite the sum over it: the visible rules then say
         nothing of [sum Nil f]. *)
      let entry = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "HiddenTests" {|theory HiddenTests where
import Algebra.BigOperators.Interval as Interval
open import Algebra.InnerProduct as InnerProduct
open import Algebra.Monoid
open import Algebra.Semiring
import Arithmetic.Natural.Basic
open import Data.Product.Basic
def coordinates : zero α ⇒ (α × α) → ℕ → α where
  coordinates u i = (case i of Zero ⇒ fst u | Suc Zero ⇒ snd u | Suc (Suc _) ⇒ 0)
lemma two_coordinates:
    fixes α : {additive_monoid, times}
      and u v : α × α
    shows InnerProduct.dot 2 (coordinates u) (coordinates v) = fst u ⋅ fst v + snd u ⋅ snd v
by (simp add: InnerProduct.dot.def Interval.sum_suc coordinates.def)
|} in
      check "the sum over two coordinates is proved, closed and at grade I"
        (List.exists closed_constructive (Theory.fact entry.theory (Ident.of_string "HiddenTests.two_coordinates")).theorems));
  finish ()
