(** Proof-producing expansion of quantifiers bounded by a closed natural.

    A quantifier over the naturals below a closed bound, [∀x < n. P x] or
    [∃x < n. P x], is the finite conjunction [P 0 ∧ P 1 ∧ … ∧ P (k - 1)] or
    the finite disjunction [P 0 ∨ … ∨ P (k - 1)], where [k] is the value of
    [n]: [⊤] and [⊥] when [k] is zero.  The instances [P j] are written
    with the binary numeral [j] and beta-reduced; their closed arithmetic is
    left to the simplifier's procedures of closed arithmetic.  A bound that
    is itself closed arithmetic, such as [2 ⋅ 4 + 1], is evaluated first.
    A quantifier whose bound mentions a variable is left as it is, so that
    nested quantifiers whose bounds depend on outer ones, as in
    [∃i < 9. ∃j < i. P i j], are expanded from the outside in as the
    simplifier revisits each instance.

    The expansion is certified by kernel inferences.  The direction from the
    quantifier to the instances specialises it at each numeral and decides
    [j < n] by the numeral evaluator ({!Evaluation.numeral_value}).  The
    converse direction reads the numeral [k] as [Suc m] by
    {!Evaluation.natural_view}, without writing it in successors, and splits
    [x < Suc m] into [x < m ∨ x = m] until the bound is [0], where
    [¬ x < 0]; these two laws of the natural order are proved once for each
    procedure by the omega test ({!Linear_arithmetic.omega_prove}) from the
    laws of the loaded ancestry registered [[algebra]], as the numeral
    evaluator reads them, at the intuitionistic grade.  An expansion is
    therefore intuitionistic whenever those laws are, which they are in the
    library.  Each instance charges a step of the caller's work. *)

val name : string
(** ["bounded_quantifiers"], the name under which the proof methods' simpset
    holds {!procedure}, and by which a proof cites it in a simplifier
    section, as in [simp only: bounded_quantifiers]. *)

val limit : int
(** The most instances one quantifier is expanded into, [65536]: a bound
    beyond it leaves the quantifier as it is. *)

val procedure : Algebra_laws.environment -> Simp.simpset -> Conversion.conversion
(** A simplification procedure rewriting [∀x < n. P x] and [∃x < n. P x] at
    the naturals, for a closed [n] whose value is at most {!limit}, to the
    conjunction or disjunction of their instances, as described above.  It
    is to be tried early, before the body is simplified at a variable that
    its instances replace, and any other term raises {!Simp.Not_applicable}. *)
