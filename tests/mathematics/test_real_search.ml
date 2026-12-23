(** Search at the reals costs about what it costs at an abstract field.
    Before a search, every class-generic rule in scope is specialised at the
    dictionaries the goal carries.  At ℝ each of [zero_real], [plus_real],
    [times_real] and [pseudo_order_real] resolves a rule's class through
    ℝ's instance to one dictionary, and a rule with several dictionaries
    was specialised once for every combination of those roots: thousands of
    copies of one instance, whose making spent the whole budget of a
    trivial blast or iprover call and whose search swamped an obtain.  Each
    case here takes a few hundred steps; the budget is well below the
    tens of thousands they took. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Field.PseudoOrdered"; "Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.OrderedSemiring";
     "Algebra.Ring.Basic"; "Algebra.Ring.Ordered"; "Algebra.Ring.PseudoOrdered"; "Algebra.Semiring";
     "Analysis.Continuity"; "Analysis.Integral.Riemann.Basic"; "Analysis.Sequence.Real";
     "Analysis.UniformContinuity.Basic"; "Analysis.UniformContinuity.PseudoOrdered";
     "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Comparison"; "Arithmetic.Real.Addition";
     "Arithmetic.Real.Archimedean"; "Arithmetic.Real.Basic"; "Arithmetic.Real.Classical";
     "Arithmetic.Real.Embedding"; "Arithmetic.Real.Multiplication"; "Arithmetic.Real.Reciprocal";
     "Order.Apartness"; "Order.Bounds"; "Order.Classical"; "Order.Linear"] end)

(* The imports of the reals' Riemann integral, with the natural numbers'
   order. *)
let preamble = {|theory RealSearch where
open import Algebra.Group.Basic
open import Algebra.Monoid
open import Algebra.Ring.Basic
open import Algebra.Ring.PseudoOrdered
open import Analysis.Continuity
open import Analysis.Integral.Riemann.Basic
open import Analysis.Sequence.Real
open import Analysis.UniformContinuity.Basic
open import Analysis.UniformContinuity.PseudoOrdered
import Arithmetic.Natural.Basic
open import Arithmetic.Natural.Comparison
open import Arithmetic.Real.Addition
open import Arithmetic.Real.Archimedean
open import Arithmetic.Real.Basic
open import Arithmetic.Real.Classical
open import Arithmetic.Real.Embedding
open import Arithmetic.Real.Multiplication
open import Arithmetic.Real.Reciprocal
open import Order.Apartness
open import Order.Bounds

|}

(* What the field and order laws add, for arithmetic and the Archimedean
   property, over the imports of the reals' Riemann integral. *)
let laws = {|open import Algebra.Field.PseudoOrdered
open import Algebra.OrderedSemiring
open import Algebra.Ring.Ordered
open import Algebra.Semiring
open import Order.Classical
open import Order.Linear

|}

(* Check a theory over the preamble with [steps] search steps in all. *)
let checked ?(extra = "") ~steps body =
  let control = Search_control.start {Search_control.default with max_steps = steps} in
  check_document ~control Fixture.theory (preamble ^ extra ^ body)

let () =
  run "an existential over a uniform sum at the reals" (fun () ->
      check_ok "blast" (checked ~steps:3_000 {|lemma late_sums:
    fixes f : ℝ → ℝ
  assumes close: ∀n h. N ≤ n ⇒ uniform_sum f a h n ≺ e
    shows ∃N. ∀n ≥ N. ∀h. uniform_sum f a h n ≺ e
using close
by blast
|});
      check_ok "iprover" (checked ~steps:3_000 {|lemma late_sums:
    fixes f : ℝ → ℝ
  assumes close: ∀n h. N ≤ n ⇒ uniform_sum f a h n ≺ e
    shows ∃N. ∀n ≥ N. ∀h. uniform_sum f a h n ≺ e
using close
by iprover
|}));
  run "an archimedean multiple obtained at the reals" (fun () ->
      check_ok "iprover" (checked ~extra:laws ~steps:3_000 {|lemma long_multiple:
    fixes d : ℝ
  assumes d_positive: 0 ≺ d
    shows ∃N : ℕ. b - a ≺ N • d
proof -
  obtain N where long: b - a ≺ N • d
    using multiple_above[OF d_positive, of (b - a)]
    by iprover
  show ?thesis
    using long
    by iprover
qed
|}));
  run "linear arithmetic at the reals" (fun () ->
      check_ok "arith" (checked ~extra:laws ~steps:3_000 {|lemma (at grade C) doubled_below:
    fixes t g a b : ℝ
  assumes positive: 0 < t
    shows t ⋅ (2 ⋅ (b - a) + 1) < g ⇒ 2 ⋅ t ⋅ (b - a) < g
using positive
by arith
|}));
  finish ()
