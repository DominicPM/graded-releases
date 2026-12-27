(** Equations in a commutative field, proved by clearing denominators.

    A quotient [x / y] is the product [x ⋅ y⁻¹], and inverses are brought
    down to inverses of their factors by [(x ⋅ y)⁻¹ = x⁻¹ ⋅ y⁻¹],
    [(x⁻¹)⁻¹ = x] and [1⁻¹ = 1], and, where the carrier has them,
    [(-x)⁻¹ = -(x⁻¹)] and [(x ^ n)⁻¹ = (x⁻¹) ^ n].  Each denominator [f] left,
    the argument of an inverse, is written as its polynomial ({!Ring}), so
    that one denominator written two ways is one.  Write [u] for [f⁻¹] and
    [m] for the largest power of [u] in a monomial of either side; each side
    is then [U ⋅ P], with [U] the product of the [u ^ m] and [P] a polynomial
    in which no [u] occurs, since a monomial [c M ∏ u^e] is [c M ∏ f^(m − e)]
    times [U] once each [f ⋅ u] is one.  The equation holds when the two
    [P] are one polynomial, which {!Ring} decides, or, where a denominator
    has an inverse within it, when this method proves them equal, to a
    nesting depth of four.

    Nothing here is trusted.  Every law is found by its statement among the
    laws the library registers [[algebra]], at the goal's dictionaries and
    within its bound, as {!Ring}'s are: the quotient's definition, the
    distributing laws above and [x ≠ 0 ⇒ x ⋅ x⁻¹ = 1], each [f ⋅ u] being an
    instance of the last under the hypothesis [f ≠ 0].  No characteristic is
    assumed.  A law that cannot be established here is a refusal naming it
    and, where a theory of the loaded ancestry that no import makes visible
    registers it, that theory.

    Where the cleared sides are not one polynomial, the equational
    assumptions of the goal are used as rewrites, as {!Ring.ring_tactic} uses
    them: with [c = 0] among the facts, [x - c ⋅ y / 2 = x] is proved.

    Each hypothesis [f ≠ 0] is discharged by a fact of the goal, a premise
    or a chained fact, [g ≠ 0] or [0 ≠ g], where [ring] proves [g] equal to
    [f], to [-f], or, for an atom [f], to the monomial [g] that has it as a
    factor; or, for a closed [f] such as a numeral, by a law registered
    [[algebra]], as that no numeral is zero in an ordered domain.  Any other
    is left as a subgoal [f ≠ 0], shown as the goal's terms are, for the
    next method or a structured proof. *)

val field_tactic : Algebra_laws.environment -> Tactics.tactic
(** Prove an equation between two terms of a commutative field, leaving
    the nonzeroness of each denominator that no fact or law gives as a
    subgoal.  Fails, saying why, when the goal is not such an equation, when
    the carrier has no commutative ring structure or no inverse here, when a
    required law cannot be established, or when the cleared sides differ,
    showing their difference and the denominators cleared. *)
