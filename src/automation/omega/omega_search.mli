(** The omega test on integer constraints, with certificates.

    A problem is a set of constraints [Σ aᵥ ⋅ v + c ≥ 0] over integer
    variables, and the search decides whether it has an integer solution.
    When it has none, the answer is a {e refutation}: a tree whose leaves are
    constraints between constants that are false, each derived from the
    problem's constraints by nonnegative integer combinations and by
    tightening, and whose branches are case splits [e ≤ i ∨ i < e] on a
    linear expression.  Nothing about the tree is trusted: a client replays
    each step with its own inference rules, which is why a step is only a
    combination, a division or a split, and why no step introduces a
    variable or a quantifier.

    {2 The search}

    The generated model search starts at zero and makes two passes over
    the constraints. It checks the resulting assignment against every
    constraint before reporting a solution.

    Equalities are eliminated first.  An equality with a unit coefficient
    solves for its variable, which is substituted everywhere by adding a
    multiple of the equality to each constraint; a constraint that is a
    combination of others is divided by the greatest common divisor of its
    coefficients, and an equality whose constant that divisor does not
    divide is false.  Where every coefficient of an equality is larger than
    one, Pugh's modular substitution is used: with [m = |aₖ| + 1] for the
    smallest coefficient [aₖ], the equation [m ⋅ σ = Σ (aᵢ mod̂ m) ⋅ xᵢ + (c
    mod̂ m)] introduces a variable [σ], which is the linear expression [-(Σ
    ⌊aᵢ / m + 1/2⌋ ⋅ xᵢ + ⌊c / m + 1/2⌋)] of the others, so that the new
    equation is the negation of the old one and no inference beyond a
    combination is needed to certify it.  The coefficients of the equality
    shrink until one is a unit.

    Before eliminating inequalities, the optional generated simplex looks
    for a nonnegative combination of the normalised constraints that gives
    a false constant. Each normalised constraint already has a derivation,
    so the combination gives a refutation of the original problem.

    Inequalities are then eliminated one variable at a time.  Each
    constraint is divided by the greatest common divisor of its coefficients,
    rounding its constant down; two constraints with the same variable part
    keep the stronger, and a pair [e + c₁ ≥ 0], [-e + c₂ ≥ 0] is false when
    [c₁ + c₂ < 0] and an equality when it is [0].  A variable with only lower
    or only upper bounds drops its constraints.  A constraint combining more
    than [k + 1] of those a run of eliminations began with, after [k]
    variables are eliminated, is implied by the others (Chernikov, Kohler) and
    is dropped.  That holds only while every constraint is the combination
    of those the run began with that it is counted as, so a run ends, and
    its constraints begin another, as soon as a constraint is divided or
    one is dropped for a stronger with the same variable part.  A variable whose lower
    coefficients are all one, or whose upper coefficients are all one, is
    eliminated {e exactly} by pairing each lower with each upper bound, the
    real shadow.  Where no variable is exact, the real shadow is tried first,
    for what it alone refutes, and otherwise Pugh's dark and grey shadows
    are used: for lower bounds [b ⋅ x + l ≥ 0] and upper bounds [-a ⋅ x + u ≥
    0], with [a] at most [a_max], the dark shadow has the constraints [a ⋅ l
    + b ⋅ u ≥ (a - 1) ⋅ (b - 1)], and the problem has a solution only if the
    dark shadow has one, or the expression [b ⋅ x + l] of some lower bound is
    at most [(a_max ⋅ b - a_max - b) / a_max] and so takes one of finitely
    many values, each an equality that the problem is also refuted with.
    The refutation splits on those cases; in the branch where every lower
    bound is above its range, the dark shadow constraints are combinations
    of the constraints and the branch's facts, plus a nonnegative constant.

    The answer is exact: a problem with no refutation has an integer
    solution, unless the search {e gave up} because a shadow needed more
    constraints or more cases than the limits allow.  Coefficients are
    integers of any size, so none is lost to overflow. *)

(** {1 Certificates}

    A refutation is a {!Linear_certificate.refutation}, the type whose
    certificates Fourier–Motzkin elimination also answers with, and its
    constraints are never strict.  A certificate's form is over the search's
    own variables, which include the variables of equalities' modular
    substitutions; {!result.expand} gives it over the problem's. *)

type outcome =
  | Refuted of Linear_certificate.refutation
  | Satisfiable  (** The problem has an integer solution. *)
  | Gave_up of string  (** Why the search stopped short of an answer. *)

type result = { outcome : outcome; expand : Linear_form.t -> Linear_form.t }
(** [expand] writes a certificate's form over the problem's variables,
    replacing the variables the modular substitutions introduced by their
    definitions. *)

(** {1 The test} *)

val first_introduced : int
(** The smallest number of a variable the search introduces: the problem's
    own variables are numbered below it. *)

val maximum_cases : int
(** How many cases of a grey shadow the search enumerates before giving up. *)

val refute : ?shortcuts:bool ->
  ?relaxation:(int * Linear_form.constraint_ array -> Linear_certificate.cert option) ->
  step:(unit -> unit) -> Linear_form.t array -> result
(** [refute ~step constraints] decides whether the constraints [f ≥ 0], with
    variables numbered below {!first_introduced}, have an integer solution.
    A refutation's hypotheses number them by position. [step] charges input
    validation, model repair, problem reduction, combinations and the
    translation of the rational relaxation and its certificate. It may raise
    to stop the search.

    [relaxation] receives the variable count and normalised inequalities
    with densely numbered variables. It must use the caller's search control
    and return a combination of the supplied rows or [None]. A declined
    proposal leaves the problem to integer elimination. [shortcuts:false]
    skips both model repair and the relaxation. Repair charges [step] once
    per batch of generated work, including the final partial batch.
    @raise Invalid_argument if an input variable is numbered at or above
    {!first_introduced}. *)
