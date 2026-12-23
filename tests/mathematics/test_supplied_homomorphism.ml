(** A homomorphism law supplied by [OF] with facts stated over other classes
    of the carrier's tower.  [product_homomorphism] asks for [h 1 = 1] and
    [h (x ⋅ y) = h x ⋅ h y] at commutative multiplicative monoids;
    [cast_one] states its [1] over an additive monoid with a one and
    [cast_multiply] its multiplication over a semiring.  At ℕ the premises
    are met through the natural numbers' instances, and the settled fact
    rewrites a cast product into a product of casts by [simp only]. *)
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.BigOperators.FiniteSet"; "Algebra.Field.Complete"; "Arithmetic.Natural.Algebra";
     "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Cast"; "Function.Basic"; "Sets.Finite.Index";
     "Sets.Finite.Set"] end)

let preamble = {|theory SuppliedHomomorphism where
open import Algebra.BigOperators.FiniteSet
open import Algebra.Field.Complete
open import Arithmetic.Natural.Basic
open import Arithmetic.Natural.Cast as NaturalCast
import Arithmetic.Natural.Algebra
open import Function.Basic
open import Sets.Finite.Index
open import Sets.Finite.Set

|}

let checked body = check_document Fixture.theory (preamble ^ body)

let () =
  run "a homomorphism law settled by OF rewrites a cast product" (fun () ->
      check_ok "simp only with the settled law" (checked {|context includes NaturalCast.Notation where
  lemma cast_product:
      fixes τ : {finite_index}
        and α : {complete_ordered_field}
        and g : τ → ℕ
      shows (↑(∏i ∈ (indices : finite_set τ). g i) : α) = (∏i ∈ indices. ↑g i)
    by (simp only: product_homomorphism[OF cast_one cast_multiply] compose_eq)
end
|}));
  run "a homomorphism law settled by OF meets its composed conclusion" (fun () ->
      check_ok "rule with the settled law" (checked {|context includes NaturalCast.Notation where
  lemma cast_product_composed:
      fixes τ : {finite_index}
        and α : {complete_ordered_field}
        and g : τ → ℕ
      shows (↑(∏i ∈ (indices : finite_set τ). g i) : α) = product indices ((↑) ∘ g)
    by (rule product_homomorphism[OF cast_one cast_multiply])
end
|}));
  finish ()
