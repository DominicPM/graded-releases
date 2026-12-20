(** A saturation prover for first-order logic with equality.

    The goal's universal, implicational and negative structure is taken
    apart as {!Blast.blast} takes it apart, what is left is denied, and the
    denial, the goal's assumptions and the supplied theorems are turned into
    clauses.  A given-clause loop saturates them under the superposition
    calculus of {!Clause} — resolution, factoring, equality resolution,
    superposition and equality factoring, restricted by the term order of
    {!Order} — until the empty clause appears.  Its theorem is a refutation,
    which is turned back into a proof of the goal and checked as
    {!Tactics.accept_tac} checks any theorem.

    {2 Clauses}

    Clausification reads the formulae into conjunctive normal form through
    the kernel.  A universal gives a variable the clause may instantiate.
    An existential not under a universal is eliminated by a fresh
    eigenvariable, and one beside other disjuncts is first moved out over
    them where an element of its type is to hand to stand in for it.  An
    existential under universals needs a Skolem function, which is
    {!Schemas.skolem} and so choice at [Ch]: it is taken only where the
    goal's bound admits [Ch], and otherwise the clause is left out.  A
    closed theorem is used at every instance of its type variables.

    Distributing a conjunction over the disjuncts beside it copies them, and
    the clauses multiply.  Where splitting a disjunct would make many of
    them, it is named instead, as Tseitin's transformation names a
    subformula: a fresh predicate stands for it in the clause, a defining
    hypothesis says what the predicate means, and the definition is
    discharged, by β-reduction, once the refutation is found.

    The calculus is first-order.  A clause whose atoms hold a λ-abstraction,
    such as a quantifier or set comprehension inside an atom, or an
    application of a variable the clause may instantiate, is left out rather
    than abstracted.  Leaving a clause out only weakens the problem: the
    prover stays sound, a failure says how many were left out, and the trace
    says which and why.  The variables of the goal's context, its
    parameters, eigenvariables and Skolem functions are fixed, and the order
    treats them as constants.

    A type may be empty, so a refutation that instantiated a universal
    nowhere still stands on an element of its type.  One is supplied from
    the goal's context, its parameters or the problem's constants, or built
    for a proposition or a function type; where none is to be had the proof
    is refused rather than the type assumed inhabited.

    {2 Grades}

    Clausifying and denying the goal use the excluded middle, so the method
    is classical: a goal whose bound does not admit [C] is refused at once,
    and the proof it finds is graded at least [C] wherever it uses a
    classical step, as {!Blast.blast}'s is.  The calculus itself adds
    nothing, since {!Clause} derives every inference intuitionistically; a
    Skolem function adds [Ch], and only where the refutation uses it.  A
    proof whose support exceeds that of the goal's statement gives way to
    an intuitionistic one from the same facts at a lower grade, where
    {!Iprover.lower} finds one, as {!Blast.blast}'s does: since the
    refutation does not record which facts its clauses came from, an
    offered fact it did not use, however classical, does not prevent the
    attempt.

    {2 Budgets}

    The loop is bounded by the number of given clauses and by the number
    of clauses it keeps, and running out of either is an ordinary failure.
    A formula that clausifies to more clauses than may be kept fails before
    the loop starts, saying so.
    It also charges the [control]'s shared step budget while collecting
    constants, estimating clauses and ordering terms, at every given clause, every
    clausification step, inference candidate and position,
    and every subsumption candidate check or matching attempt. Subsumption
    also has a local heuristic cap: beyond
    it a potentially redundant clause is retained. It polls cancellation — the
    means by which a host imposes a deadline — at every inference; those
    raise {!Search_control.Resource_limit} and {!Search_control.Cancelled},
    which are not ordinary failures.

    Nothing here is trusted: the clausifier and the loop decide which
    theorems to combine, and every one is built through the kernel. *)

open Kernel

(** {1 Limits} *)

(** [given] bounds the clauses selected, [retained] the clauses kept. *)
type limits = { given : int; retained : int }

(** 300 given clauses and 5000 kept. *)
val default_limits : limits

(** {1 The tactic} *)

(** Prove the goal from its assumptions and the supplied theorems.  Both
    limits must be positive.  Without [control], each invocation allocates
    a fresh budget. Kernel work during the tactic polls the control for
    cancellation. *)
val resolution : ?limits:limits -> ?control:Search_control.t -> thm list -> Tactics.tactic

val propositional : ?control:Search_control.t ->
  ?decision:(term -> thm) -> ?circuits:(Tactics.goal -> Circuit_clauses.t) ->
  refute:(Clause.t list -> thm) -> thm list -> Tactics.tactic
(** Use the checked clausification and final discharge around an external
    propositional refuter. Quantified formulas and arbitrary higher-order
    subterms inside atoms remain opaque; no Skolem functions or domain
    inhabitants are introduced for them. The control's work allowance alone
    bounds clausification; there is no separate clause limit.

    With [circuits], a reader created for the goal, a local definition is
    clausified at a fresh variable defined by its value rather than by
    substituting the value, and every atom the reader can read, a reflected
    gate or definition, is defined once by its own clauses
    ({!Circuit_clauses}), so a circuit that shares its signals is encoded
    linearly. Each definition is discharged by instantiating its variable at
    its value. The callback must return an actual
    kernel theorem of falsity from the supplied clauses. The ordinary final
    checks reject extra hypotheses, context or grade. Without [decision], this
    classical preparation requires a goal bound admitting [C]; the callback
    itself need not introduce any classical principle.

    [decision p], when supplied, must derive exactly [p ∨ ¬p]. It replaces
    every classical decision used by propositional clausification and final
    denial elimination, including decisions transported through fresh Tseitin
    definitions. A caller may refuse unsupported formulae. The resulting proof
    retains the actual decision theorems' hypotheses and grades; final goal
    checks remain mandatory. No classical bound is required on this path. *)
