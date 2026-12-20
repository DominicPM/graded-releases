(** A premise that another premise rewrites has been used, not lost: mutual
    premise simplification keeps only its normal form. Retaining its
    original equation as well would give the conclusion a rule competing
    with the one that rewrote it. The complex numbers make this visible: the
    rewritten premise splits into real and imaginary components, and the
    competing rule leaves a residual goal in those components. *)
open Check

module Complex = Fixture.Make (struct let theories =
    ["Algebra.Field.Complete"; "Algebra.Monoid"; "Algebra.Ring.Basic"; "Algebra.Semiring";
     "Arithmetic.Complex.Basic"; "Arithmetic.Complex.Field"; "Arithmetic.Integer.Basic";
     "Arithmetic.Integer.Cast"] end)

let header = {|theory PremiseUse where
open Algebra.Field.Complete
open Algebra.Monoid
open Algebra.Ring.Basic
open Algebra.Semiring
open Arithmetic.Complex.Basic
open Arithmetic.Complex.Field
open Arithmetic.Integer.Basic
open Arithmetic.Integer.Cast
hide notation Prelude.Operations.scaling
|}

let () =
  run "a premise rewritten by another premise keeps no competing rewrite" (fun () ->
      check_ok "a value equation and its vanishing" (check_document Complex.theory (header ^ {|
lemma vanishing_value:
    fixes β : {complete_ordered_field}
      and MU : (α → complex β) → α → complex β
      and psi : α → complex β
      and delta : (α → complex β) → ℤ
      and a : α
  assumes value: ∀x. MU psi x = of_int (delta psi) ⋅ psi x
    shows MU psi a = 0 ⇒ of_int (delta psi) ⋅ psi a = 0
proof
  assume zero: MU psi a = 0
  have MU psi a = of_int (delta psi) ⋅ psi a
    using value
    by blast
  then show of_int (delta psi) ⋅ psi a = 0
    using zero
    by simp
qed
|})));
  finish ()
