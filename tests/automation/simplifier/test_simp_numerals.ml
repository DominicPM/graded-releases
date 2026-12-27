(** Numerals in the simplifier.

    A comparison of numerals at a carrier other than ℕ is decided by the
    literal procedures with its numerals whole, wherever the carrier's laws
    are imported. Without the numeral equations a natural numeral stays
    whole too: it meets a function's own [Zero] and [Suc] patterns by its
    successor view, and nowhere else is it unfolded. *)
open Graded
open Check

module Field = Fixture.Make (struct let theories =
    ["Algebra.Field.Basic"; "Algebra.Field.Ordered"; "Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.OrderedSemiring";
     "Algebra.Ring.Basic"; "Algebra.Ring.Ordered"; "Algebra.Semiring"] end)

let field_header = {|theory FieldNumerals where
open Algebra.Field.Basic
open Algebra.Field.Ordered
open Algebra.Group.Basic
open Algebra.Monoid
open Algebra.OrderedSemiring
open Algebra.Ring.Basic
open Algebra.Ring.Ordered
open Algebra.Semiring
|}

(* The integers' order and ring laws, and not the naturals'
   multiplication. *)
let text = {|theory IntegerComparison where

import Algebra.Group.Basic
import Algebra.Monoid
import Algebra.OrderedSemiring
import Algebra.Ring.Basic
open import Algebra.Ring.Ordered
import Algebra.Semiring
open import Arithmetic.Integer.Basic
open import Arithmetic.Integer.Order
|}

(* The naturals' parity and division, and a recursion on two successors. *)
let naturals = {|theory NaturalNumerals where

open import Arithmetic.Natural.Basic
open import Arithmetic.Natural.Comparison
open import Arithmetic.Natural.Division
open import Arithmetic.Natural.Parity
open import Data.Boolean.Basic

/// Half of a natural, rounded down, by recursion on two successors.
fun halves : ℕ → ℕ where
  halves Zero = Zero |
  halves (Suc Zero) = Zero |
  halves (Suc (Suc n)) = Suc (halves n)
|}

let () =
  let theory = (snd (Library_fixture.load_with (Foundation.create (Bootstrap.create ())) "IntegerComparison" text))
                 .Theory_loader.theory in
  run "an integer comparison of whole numerals is decided where the naturals do not multiply" (fun () ->
      (* The comparison as [simp del: numeral.simps] meets it, its numeral
         whole. Every law of the integers was refused for want of a carrier
         at the naturals, which only the laws of powers and of scaling
         mention, so [0 < 2] was left alone. *)
      let control = Search_control.start Search_control.default in
      let equations = (Theory.fact theory (Ident.of_string "Prelude.Operations.numeral.simps")).Theory.theorems in
      let simplifier = Simp.delsimps (Theory.simplifier theory ~control) equations in
      let goal = Theory.parse_term theory "(0 : ℤ) < 2" in
      check "the comparison simplifies to truth without the numeral equations"
        (Kernel.alpha_equal (Syntax.right_side (Kernel.conclusion (Simp.simp_conversion simplifier goal)))
           Syntax.truth_term));
  let naturals = (snd (Library_fixture.load_with (Foundation.create (Bootstrap.create ())) "NaturalNumerals" naturals))
                   .Theory_loader.theory in
  let control () = Search_control.start Search_control.default in
  let equations = (Theory.fact naturals (Ident.of_string "Prelude.Operations.numeral.simps")).Theory.theorems in
  let whole () = Simp.delsimps (Theory.simplifier naturals ~control:(control ())) equations in
  let show = Printer.string_of_term (Printer.options (Theory.syntax naturals)) in
  let simplified ss text = Syntax.right_side (Kernel.conclusion (Simp.simp_conversion ss (Theory.parse_term naturals text))) in
  let gives ss text expected =
    let result = simplified ss text and wanted = Theory.parse_term naturals expected in
    check_eq ~equal:Kernel.alpha_equal (text ^ " simplifies to " ^ expected) ~show result
      (Syntax.right_side (Kernel.conclusion (Simp.simp_conversion ss wanted))) in
  run "a numeral meets the successor patterns of a function's own equations" (fun () ->
      gives (whole ()) "evenb 2" "True";
      gives (whole ()) "evenb 7" "False";
      gives (whole ()) "halves 5" "(2 : ℕ)";
      gives (whole ()) "(case 2 of Zero ⇒ (0 : ℕ) | Suc k ⇒ k + 7)" "(8 : ℕ)";
      check "the view stands for the equations: without them the call stays"
        (Kernel.alpha_equal (simplified (Simp.delsimps (whole ()) (Theory.fact naturals (Ident.of_string "halves.simps")).Theory.theorems) "halves 5")
           (Theory.parse_term naturals "halves 5")));
  run "a numeral stays whole where no equation of the head asks for a successor" (fun () ->
      let ss = whole () in
      List.iter (fun text ->
          check (text ^ " is not written in successors") (not (contains "Suc" (show (simplified ss text)))))
        [ "(x : ℕ) + 7"; "7 ⋅ (x : ℕ)"; "(x : ℕ) < 4611686018427387904" ]);
  run "a rule stated in successors meets a numeral kept whole" (fun () ->
      (* [double_mod_two] and [odd_double_mod_two] are stated at
         [Suc (Suc Zero)], which the folding of closed arithmetic writes as
         [2] in the goal, so the rules' own argument is brought to it. *)
      gives (whole ()) "((n : ℕ) + n) mod 2" "(0 : ℕ)";
      gives (whole ()) "Suc ((n : ℕ) + n) mod 2" "(1 : ℕ)");
  run "a large numeral stays whole without the numeral equations" (fun () ->
      (* With the numeral equations the simplifier writes the bound in
         successors and runs out of work; without them each closes. *)
      let less = (Theory.fact naturals (Ident.of_string "less_iff_suc_le")).Theory.theorems in
      let proves ss text = match simplified ss text with
        | result -> Kernel.alpha_equal result Syntax.truth_term
        | exception Search_control.Resource_limit _ -> false in
      List.iter (fun text ->
          check (text ^ " is proved with the numerals whole") (proves (Simp.addsimps (whole ()) less) text);
          check (text ^ " is not proved with the numerals unfolded")
            (not (proves (Simp.addsimps (Simp.addsimps (whole ()) equations) less) text)))
        [ "(n : ℕ) < 4611686018427387904 ⇒ n < 4611686018427387904 ∧ ⊤";
          "(f : ℕ → ℕ) 4611686018427387904 = f (4611686018427387903 + 1)";
          "(n : ℕ) < 2 ^ 62 ⇒ n + 1 ≤ 2 ^ 62" ]);
  run "a fact stating a numeral of a carrier rewrites a goal in which the simplifier has unfolded it" (fun () ->
      (* The goal's [2] is written [1 + 1] before the fact is tried, so the
         fact's left side is prepared as the goal has been. *)
      let accepted name body =
        check_ok name (check_document Field.theory (field_header ^ body)) in
      accepted "cited fact" {|
lemma cited_fact:
    fixes α : {linear_ordered_field}
      and c l k : α
  assumes h: c ⋅ l ⋅ l / 2 = k
    shows c ⋅ l ⋅ l / 2 + 0 = k
by (simp add: h)
|};
      accepted "cited fact under a binder and a context" {|
lemma cited_fact_context:
    fixes α : {linear_ordered_field}
      and c l k : α
      and f : α → α
  assumes h: c ⋅ l ⋅ l / 2 = k
    shows f (c ⋅ l ⋅ l / 2) = f k
by (simp add: h)
|};
      accepted "numerals kept whole" {|
lemma cited_fact_whole:
    fixes α : {linear_ordered_field}
      and c l k : α
  assumes h: c ⋅ l ⋅ l / 2 = k
    shows c ⋅ l ⋅ l / 2 + 0 = k
by (simp del: numeral.simps add: h)
|});
  finish ()
