(** The numeral evaluator's carriers: prelude digits do not imply an
    imported natural arithmetic carrier, and where the laws are visible an
    operation on numerals is computed in binary, never by a recursion along
    the numerals. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories = ["Prelude.Num"] end)

let () =
  run "optional natural quotation refuses unavailable carrier laws" (fun () ->
      let control = Search_control.start Search_control.default in
      let algebra = Theory.algebra Fixture.theory ~control ~show:(fun _ -> "term") in
      let goal = Tactics.mk_goal ~bound:World.choice Syntax.truth_term in
      let numerals = Option.get (Evaluation.numerals algebra goal) in
      check "digit syntax alone does not authorize compact natural quotation"
        (Evaluation.natural_machine_term_opt numerals 0 = None);
      check "the required API reports ordinary unavailable evidence rather than a private exception"
        (match Evaluation.natural_machine_term numerals 0 with
         | _ -> false | exception Refusal.Refused message -> contains message "unavailable");
      invalid_with "invalid negative requests remain API errors"
        "Evaluation.natural_machine_term: negative value"
        (fun () -> Evaluation.natural_machine_term_opt numerals (-1)));
  run "an operation on numerals is a search step, however many digits they have" (fun () ->
      (* A hundred steps of a 64-bit generator, each five operations on
         numerals of twenty digits, the state used twice.  The digits are
         work within an operation, charged as the kernel's inferences are,
         so the theory's search steps are a few thousand, not the hundreds of
         thousands that one step per digit made of them; and the state, left
         unevaluated until the end, is one shared term that the evaluation's
         equations compare node by node, not path by path. *)
      let text = {|theory Generated where
import Arithmetic.Natural.Addition
import Arithmetic.Natural.Algebra
open import Arithmetic.Natural.Basic
open import Arithmetic.Natural.Bitwise
open import Arithmetic.Natural.Division

/// Step a 64-bit linear congruential generator and mix its high bits down.
fun iterate : ℕ → ℕ → ℕ where
  iterate Zero x = x |
  iterate (Suc n) x = iterate n (((x ⋅ 6364136223846793005 + 1442695040888963407) mod 18446744073709551616) XOR (x >> 33))

lemma generated:
  shows iterate 100 1 = 16923790388986525420
by compute
|} in
      let steps = ref 0 in
      match Library_fixture.load_with ~on_steps:(fun used -> steps := used) (Foundation.create (Bootstrap.create ())) "Generated" text with
      | _ -> check (Printf.sprintf "the generator's steps are counted by operation (%d)" !steps) (!steps < 20_000)
      | exception Failure message -> check ("the generator computes: " ^ message) false);
  run "arith survives a refusal to evaluate a term under =" (fun () ->
      (* Scaling out the denominator, arith evaluates terms that do not
         evaluate, and the refusal looks for the definitions they apply.
         [=] names no fact: asking for [=.def] was refused by the guarded
         fact lookup, which no handler of arith's caught, as in
         Analysis.Logarithm. *)
      let text = {|theory Scaled where
open import Algebra.Field.Basic as Field
open import Algebra.Field.Complete
open import Algebra.Field.Ordered
open import Algebra.Group.Basic
open import Algebra.Monoid
open import Algebra.OrderedSemiring
open import Algebra.Ring.Basic
open import Algebra.Ring.Ordered
open import Algebra.Semiring
open import Order.Linear

lemma scaled:
    fixes α : {complete_ordered_field}
      and x : α
      and f : α → α
  assumes endpoint: x + (1 - x) = 1
      and origin: f 1 = 0
      and lower: (1 - x) / (x + (1 - x)) ≤ f (x + (1 - x)) - f x
    shows 1 - x ≤ -f x
using lower
by (simp only: endpoint origin fraction.def Field.inverse_one multiplicative_monoid.right_one; arith)
|} in
      match Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "Scaled" text with
      | _ -> ()
      | exception Failure message -> check ("the bound is proved: " ^ message) false);
  finish ()
