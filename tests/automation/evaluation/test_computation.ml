(* The compute method: closed computations over Booleans, numerals, lists,
   pairs, options and records, evaluated by the equations of the functions
   they call, every step a kernel inference.  The goals here are enumerations
   and checkers that the simplifier reaches only by a long rewriting search,
   which compute does by sharing the terms it has evaluated. *)

open Graded
open Check

module Intervals = Fixture.Make (struct let theories =
    ["Analysis.IntervalArithmetic.Expression"; "Arithmetic.Integer.Basic"; "Data.Boolean.Basic"; "Data.List.Basic";
     "Order.Interval"] end)

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.Numeral"; "Algebra.OrderedSemiring"; "Algebra.Repetition";
     "Algebra.Ring.Basic"; "Algebra.Semiring"; "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra";
     "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Comparison"; "Arithmetic.Natural.Decision";
     "Data.Boolean.Basic"; "Data.Char.Equality"; "Data.List.Basic"; "Data.List.Equality"; "Data.Maybe.Basic";
     "Data.Nat.Equality"; "Data.Product.Basic"; "Data.String.Basic"; "Foundations.DecidableEquality"; "Function.Basic";
     "Order.Linear"] end)

let theory = Fixture.theory

let header = {|open import Arithmetic.Natural.Basic
open import Data.Boolean.Basic
open import Data.List.Basic as List
open import Data.List.Equality
open import Data.Maybe.Basic
open import Data.Nat.Equality
open import Data.Product.Basic
open import Foundations.DecidableEquality
open import Function.Basic
|}

let check_lemmas ?control body =
  check_document ?control theory ("theory ComputationExamples where\n" ^ header ^ body ^ "\n")

let proves name body = check_ok name (check_lemmas body)

(* A refusal is pinned by the start of its message, so that a different check
   refusing the same text cannot pass for compute. *)
let refuses name ~message body =
  match check_lemmas body with
  | Error (diagnostic : Diagnostic.t) ->
      check (name ^ ": " ^ (Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message)
        ((Diagnostic.code_name diagnostic.code) = "proof.failed" && String.starts_with ~prefix:message diagnostic.message)
  | Ok _ -> check (name ^ " (accepted)") false

(* A refusal whose message mentions [phrase]. *)
let refuses_saying name ~phrase body =
  match check_lemmas body with
  | Error (diagnostic : Diagnostic.t) ->
      check (name ^ ": " ^ (Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message)
        ((Diagnostic.code_name diagnostic.code) <> "" && contains diagnostic.message phrase)
  | Ok _ -> check (name ^ " (accepted)") false

(* The definitions the computations below call. *)
let definitions = {|structure point =
  px : ℕ,
  py : ℕ

def swap_point : point → point where
  swap_point p = mk_point (py p) (px p)

fun fibonacci : ℕ → ℕ × ℕ where
  fibonacci Zero = (0, 1) |
  fibonacci (Suc n) = (snd (fibonacci n), fst (fibonacci n) + snd (fibonacci n))

def twice : ℕ → ℕ where
  twice n = n + n

fun sum_to : ℕ → ℕ where
  sum_to Zero = 0 |
  sum_to (Suc n) = Suc n + sum_to n

fun subsets : list ℕ → list (list ℕ) where
  subsets Nil = [[]] |
  subsets (x # xs) = subsets xs ++ List.map (λs. x # s) (subsets xs)
|}

let () =
  run "a comparison of recursively shared record values" (fun () ->
      (* Each step refers to the same earlier record four times. Replacing
         inference inputs by separately interned copies makes transitivity
         revisit that shared graph as a tree. Bound total kernel work rather
         than depending on machine speed. *)
      Work_budget.with_limit ~steps:2000000 ~poll:(fun () -> ()) (fun () ->
          proves "shared record comparison reconstructs within its work bound" {|
structure shared_point =
  first : ℕ,
  second : ℕ

def duplicate_point : shared_point → shared_point where
  duplicate_point p = mk_shared_point (first p + second p) (first p + second p)

fun repeated_point : ℕ → shared_point where
  repeated_point Zero = mk_shared_point 1 1 |
  repeated_point (Suc n) = duplicate_point (repeated_point n)

lemma shared_comparison:
  shows (first (repeated_point 24) == second (repeated_point 24)) = True
by compute|}));
  run "interval products whose corner products share their parts" (fun () ->
      (* The product of two intervals names its four corner products once
         and mentions each twice, in the least and the greatest, and the
         next product mentions the previous interval's endpoints twice
         more, so that the unevaluated enclosure of a sixth power is a
         graph exponentially larger as a tree. The numeral evaluator
         grounds the dictionaries of an operation and of its literal
         operands without walking the operands, so the work stays
         proportional to the graph. Bound total kernel work rather than
         depending on machine speed. *)
      Work_budget.with_limit ~steps:400000 ~poll:(fun () -> ()) (fun () ->
          check_ok "the enclosure of a sixth power is computed"
            (check_document Intervals.theory {|theory SharedCorners where
open import Analysis.IntervalArithmetic.Expression
open import Arithmetic.Integer.Basic
open import Data.Boolean.Basic
open import Data.List.Basic
open import Order.Interval

lemma sixth_power:
  shows positive_on no_primitives 1048576 [Interval 1048576 1048576] (power 6 (Variable 0) : expression unit) = True
by compute
|})));

  run "a record checked by its own definitions" (fun () ->
      let checker = {|structure adjacency =
  vertex : ℕ,
  neighbours : list ℕ

fun row_of : ℕ → list adjacency → list ℕ where
  row_of v Nil = Nil |
  row_of v (r # rs) = if vertex r == v then neighbours r else row_of v rs

def symmetric : list adjacency → bool where
  symmetric rows = List.allb (λr. List.allb (λw. List.anyb (λx. x == vertex r) (row_of w rows)) (neighbours r)) rows

|} in
      proves "the whole check is one computation" (checker ^ {|def triangle : list adjacency where
  triangle = [mk_adjacency 1 [2;3]; mk_adjacency 2 [1;3]; mk_adjacency 3 [1;2]]
lemma checked:
  shows lift (symmetric triangle)
by compute|});
      refuses "a row that does not list its neighbour back" ~message:"compute: the goal computes to false"
        (checker ^ {|def broken : list adjacency where
  broken = [mk_adjacency 1 [2;3]; mk_adjacency 2 [1;3]; mk_adjacency 3 [1]]
lemma wrong:
  shows lift (symmetric broken)
by compute|}));
  run "equations supplied by the call" (fun () ->
      refuses_saying "a supplied fact that is no equation" ~phrase:"is not a computation equation: it is not an equation"
        (definitions ^ {|lemma trivial:
  shows ⊤
by truth
lemma holds:
  shows twice 3 = 6
by (compute add: trivial)|});
      refuses_saying "a supplied equation with a premise" ~phrase:"is not a computation equation: it is conditional on premises"
        (definitions ^ {|lemma conditional:
  fixes n : ℕ
  shows n = 0 ⇒ twice n = 0
by (auto simp: twice.def)
lemma holds:
  shows twice 3 = 6
by (compute add: conditional)|});
      refuses_saying "a supplied equation repeating a variable below a constructor" ~phrase:"it repeats a variable below a constructor"
        ({|def twin : list ℕ → bool where
  twin xs = (List.length xs == 2)

lemma twin_pair:
  fixes x : ℕ
  shows twin [x; x] = True
by compute

lemma use_it:
  shows twin [1; 1] = True
by (compute add: twin_pair)|});
      (* A parameter of a supplied equation that its left side does not
         bind is refused: matching could never determine it. *)
      refuses_saying "a supplied equation with a variable only on its right side"
        ~phrase:"is not a computation equation: a variable of it does not occur on its left side"
        (definitions ^ {|lemma right_only:
  shows ∀n : ℕ. twice 0 = 0 ⋅ n
by (simp add: twice.def)
lemma holds:
    fixes m : ℕ
  shows fst (twice 0, m) = 0
by (compute (opaque twice) add: right_only)|}));
  run "refusals" (fun () ->
      refuses "a wrong value" ~message:"compute: the goal computes to false" (definitions ^ {|lemma wrong:
  shows fst (fibonacci 10) = 56
by compute|});
      (* Unequal values are told apart by their type's equality test, so
         the equation [=] of lists of naturals is decided; at a type with no
         test, as of functions, it is closed only when its two sides come to
         the same value, and is otherwise left as the goal. *)
      proves "the equation of unequal values decided by the test" {|lemma unequal_values:
  shows ([1;2] : list ℕ) ≠ [1;3]
by compute|};
      (match check_lemmas {|lemma unequal_functions:
  shows Just (λn : ℕ. n) ≠ Nothing
by compute|} with
       | Error (diagnostic : Diagnostic.t) ->
           check ("an equation at a type without a test is left: " ^ (Diagnostic.code_name diagnostic.code))
             (List.mem (Diagnostic.code_name diagnostic.code) ["proof.incomplete"; "proof.failed"])
       | Ok _ -> check "an equation at a type without a test (accepted)" false);
      refuses "nothing to compute" ~message:"compute: nothing here computes" {|lemma symbolic:
  fixes n : ℕ
  shows n = n
by compute|};
      refuses "a constant without equations is named" ~message:"compute: nothing here computes; no computation equation for" {|specification secret : ℕ → ℕ where lift (secret n == n)
by (unique; (witness (λn : ℕ. n) | intro); auto)

lemma opaque:
  shows secret 2 = secret 2
by compute|};
      refuses_saying "a section compute ignores" ~phrase:"compute takes only add: facts" (definitions ^ {|lemma twice_three:
  shows twice 3 = 6
by (compute del: twice.def)|});
      refuses_saying "an exclusive section" ~phrase:"compute takes only add: facts" (definitions ^ {|lemma twice_three:
  shows twice 3 = 6
by (compute only: twice.def)|});
      refuses_saying "two limits" ~phrase:"compute takes at most one option" (definitions ^ {|lemma twice_three:
  shows twice 3 = 6
by (compute (limit 1) (limit 2))|});
      refuses_saying "an unknown option" ~phrase:"compute accepts (limit n)" (definitions ^ {|lemma twice_three:
  shows twice 3 = 6
by (compute (depth 2))|}));
  run "opaque operations" (fun () ->
      (* An opaque operation is neither unfolded nor computed inside: the
         pair is taken apart around it, so the goal meets its assumption as
         written. Without the option the operation computes to its value,
         and the assumption no longer matches. *)
      let operations = {|def twice : ℕ → ℕ where
  twice n = n + n

def thrice : ℕ → ℕ where
  thrice n = n + n + n
|} in
      proves "an opaque operation is left folded" (operations ^ {|lemma kept:
    fixes P : ℕ → prop
  assumes P (twice 3)
    shows P (fst (twice 3, (0 : ℕ)))
by (compute (opaque twice); assumption)|});
      refuses_saying "without the option it computes" ~phrase:"assumption" (operations ^ {|lemma computed:
    fixes P : ℕ → prop
  assumes P (twice 3)
    shows P (fst (twice 3, (0 : ℕ)))
by (compute; assumption)|});
      proves "the option repeats" (operations ^ {|lemma both_kept:
    fixes P : ℕ → ℕ → prop
  assumes P (twice 3) (thrice 2)
    shows P (fst (twice 3, (0 : ℕ))) (snd ((0 : ℕ), thrice 2))
by (compute (opaque twice) (opaque thrice); assumption)|});
      proves "an operator names its operation" {|lemma sum_kept:
    fixes P : ℕ → prop
      and m n : ℕ
  assumes P (m + n)
    shows P (fst (m + n, (0 : ℕ)))
by (compute (opaque ((+) : ℕ → ℕ → ℕ)); assumption)|};
      refuses_saying "a value is no operation" ~phrase:"compute (opaque t) takes an operation" (operations ^ {|lemma value:
  shows fst (twice 3, (0 : ℕ)) = 6
by (compute (opaque (twice 3)))|});
      refuses_saying "a variable is no operation" ~phrase:"compute (opaque t) takes an operation" {|lemma variable:
    fixes f : ℕ → ℕ
  shows fst (f 3, (0 : ℕ)) = f 3
by (compute (opaque f))|};
      proves "an abstraction applying an operation names it" (operations ^ {|lemma abstraction_kept:
    fixes P : ℕ → prop
  assumes P (twice 3)
    shows P (fst (twice 3, (0 : ℕ)))
by (compute (opaque (λn : ℕ. twice n)); assumption)|});
      refuses_saying "an abstraction is no operation" ~phrase:"compute (opaque t) takes an operation" {|lemma abstraction:
  shows fst ((3 : ℕ) + 1, (0 : ℕ)) = 4
by (compute (opaque (λn : ℕ. n + 1)))|});
  run "equations of a grade above the goal's" (fun () ->
      (* A written grade is a ceiling, not evidence that a proof used it.
         Lift a checked equation explicitly so this tests genuine support. *)
      let local = (success (check_lemmas "def seven : ℕ where\n  seven = 7\n")).theory in
      let parse = Parser.parse_term (Theory.syntax local) ~scope:(Theory.scope local) in
      let control = Search_control.start Search_control.default in
      let algebra = Theory.algebra local ~control ~show:(fun _ -> "graded equation") in
      let environment = Theory.computation local ~simplifier:Simp.basic_ss algebra in
      let equation = List.hd (Theory.fact local (Ident.of_string "ComputationExamples.seven.def")).theorems in
      let stronger = Kernel.lift World.classical equation in
      check "the supplied equation actually records classical support"
        (Kernel.grade stronger = World.classical);
      let input = parse "seven + 1" in
      let goal bound = Tactics.mk_goal ~bound (Syntax.make_equation (input, parse "(8:ℕ)")) in
      check "a genuinely stronger computation equation is refused"
        (match Computation.compute_conversion environment (goal World.intuitionistic) [stronger] input with
         | _ -> false
         | exception Refusal.Refused {reason = message; _} -> contains message "stronger grade");
      let proof = Computation.compute_conversion environment (goal World.classical) [stronger] input in
      check "the equation is used within its actual grade"
        (Kernel.grade proof = World.classical && Kernel.hypotheses proof = []
         && Kernel.alpha_equal (Syntax.right_side (Kernel.conclusion proof)) (parse "(8:ℕ)")));
  run "a computation whose unchanged parts recur proves the equation of its value" (fun () ->
      (* The subsets of a list mention those of its tail twice, under the
         append and under the map, whose function stays as written: the
         theorem is the equation of the call with its value, at I and with
         no hypotheses. *)
      let local = (success (check_lemmas definitions)).theory in
      let parse = Parser.parse_term (Theory.syntax local) ~scope:(Theory.scope local) in
      let control = Search_control.start Search_control.default in
      let algebra = Theory.algebra local ~control ~show:(fun _ -> "subsets") in
      let environment = Theory.computation local ~simplifier:Simp.basic_ss algebra in
      let input = parse "subsets [2;3;4]"
      and value = parse "([[];[4];[3];[3;4];[2];[2;4];[2;3];[2;3;4]] : list (list ℕ))" in
      let statement = Syntax.make_equation (input, value) in
      let proof = Computation.compute_conversion environment (Tactics.mk_goal ~bound:World.intuitionistic statement) [] input in
      check "the subsets of [2;3;4] at I"
        (Kernel.grade proof = World.intuitionistic && Kernel.hypotheses proof = []
         && Kernel.alpha_equal (Kernel.conclusion proof) statement));
  run "the rewrite limit" (fun () ->
      match check_document theory ("theory Limited where\n" ^ header ^ definitions
                                   ^ {|lemma bounded:
  shows sum_to 200 = 20100
by (compute (limit 100))|} ^ "\n") with
      | Error (diagnostic : Diagnostic.t) ->
          check ("the limit: " ^ (Diagnostic.code_name diagnostic.code)) ((Diagnostic.code_name diagnostic.code) = "proof.resource" && diagnostic.exhausted);
          check ("the limit is named: " ^ diagnostic.message) (contains diagnostic.message "more than 100 certified rewrites")
      | Ok _ -> check "the limit (accepted)" false);
  run "the logical tidy walks as large a value as the computation built" (fun () ->
      (* The value is a proposition about a list of six thousand elements,
         which the logical simplifier walks to close it; its work is bounded
         by the computation's rewrite limit, not by the simplifier's default
         allowance of ten thousand steps. *)
      proves "a large value is tidied" (definitions ^ {|lemma large_value:
  fixes P : list ℕ → prop
  shows P (replicate 6000 0) ⇒ P (replicate 6000 0)
by compute|}));
  run "an equality test where the numeral evaluator lacks its laws" (fun () ->
      (* The fixture's theory sees every law the numeral evaluator uses.  A
         theory importing only what the goal names does not see the order
         laws that decide a test of numerals; the test's own recursion then
         computes it, as it does a call of [Data.Nat.Equality.eq_nat.equal]. *)
      let imports = ["Algebra.Numeral"; "Algebra.Semiring"; "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra";
                     "Arithmetic.Natural.Basic"; "Data.Boolean.Basic"; "Data.List.Basic as List";
                     "Data.Nat.Equality"; "Foundations.DecidableEquality"] in
      let loads name body =
        let text = "theory Narrow where\n"
                   ^ String.concat "" (List.map (fun i -> "open import " ^ i ^ "\n") imports) ^ body ^ "\n" in
        match Library_fixture.load_text Fixture.foundation "Narrow" text with
        | _ -> check name true
        | exception Failure message -> check (name ^ ": " ^ message) false in
      loads "a test of numerals" {|lemma tested:
  shows ((1 : ℕ) == 2) = False ∧ ((3 : ℕ) == 3) = True
by compute|};
      loads "a test of constructor terms" {|lemma successors:
  shows lift (notb (Zero == Suc Zero))
by compute|};
      loads "a filter by the test" {|lemma filtered:
  shows List.filter (λn : ℕ. notb (n == 2)) [1;2;3;2;4] = [1;3;4]
by compute|});
  run "integer comparisons under a pattern are decided in binary" (fun () ->
      (* [<?] at ℤ is decided by comparing naturals, whose test recurses by
         [Zero] and [Suc] and is declared in a theory not imported here.
         With the numeral laws of the naturals visible, the numeral
         evaluator decides each comparison, so a constant of a million costs
         no more rewrites than one of a hundred. *)
      let text = {|theory Bounded where
open import Algebra.Group.Basic
open import Algebra.Monoid
open import Algebra.OrderedSemiring
open import Algebra.Ring.Basic
open import Algebra.Semiring
open import Arithmetic.Integer.Basic
open import Arithmetic.Integer.Discrete
open import Arithmetic.Integer.Order
import Arithmetic.Natural.Addition
import Arithmetic.Natural.Algebra
import Arithmetic.Natural.Basic
open import Data.Boolean.Basic
open import Data.Maybe.Basic
open import Order.Linear

fun below : maybe ℤ → bool where
  below Nothing = False |
  below (Just x) = (x + 1 <? 100)

lemma bounded:
  shows below (Just 99) = False ∧ below (Just 98) = True ∧ below (Just (-101)) = True
    ∧ below (Just 1000000) = False ∧ below (Just (-1000000)) = True ∧ below Nothing = False
by (compute (limit 2000))
|} in
      match Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "Bounded" text with
      | entry ->
          check "the comparisons are proved, closed and at grade I"
            (List.exists closed_constructive (Theory.fact entry.theory (Ident.of_string "Bounded.bounded")).theorems)
      | exception Failure message -> check ("the comparisons are decided: " ^ message) false);
  run "a value built at a class is the value written at its instance" (fun () ->
      (* [zeros] builds its [0] at a linear ordered field; at ℚ that zero is
         reached from the instance through superclass coercions, one of
         them declared in Arithmetic.Rational.CharacteristicZero, which is
         not imported. Its value names the instance the coercions reach, the
         zero of ℚ, as the written [0 : ℚ] does, so that the two lists are
         the same value. *)
      let text = {|theory Zeros where
open import Algebra.Field.Ordered
import Arithmetic.Natural.Addition
open import Arithmetic.Rational.Basic
open import Arithmetic.Rational.Order
open import Data.List.Basic

def zeros : linear_ordered_field α ⇒ ℕ → list α where
  zeros n = replicate n 0

lemma zero_list:
  shows zeros 1 = [(0 : ℚ)]
by compute
|} in
      match Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "Zeros" text with
      | entry ->
          check "the list equation is proved, closed and at grade I"
            (List.exists closed_constructive (Theory.fact entry.theory (Ident.of_string "Zeros.zero_list")).theorems)
      | exception Failure message -> check ("the generic zero is the zero of ℚ: " ^ message) false);
  finish ()
