(** The finite domains of bounded natural entries, as facts for [sat].

    An entry is a natural number named by a free variable applied to natural
    literals, as [c 3] or [f 1 2], or by a free variable alone. Where the
    propositions given mention an atom [t < r], [r] a natural literal, the
    entry [t] ranges over [0, …, r − 1], and three families of theorems,
    each proved in the kernel at grade [I], tell a propositional search so:
    - [⊢ t < r ⇒ t = 0 ∨ … ∨ t = r − 1], by {!Bounded_expansion};
    - [⊢ t = i ⇒ t = j ⇒ ⊥] for distinct [i] and [j] below [r], deciding
      [i = j] by numeral evaluation;
    - for each other atom [A] mentioning bounded entries [t1, …, tm] and each
      assignment of values [k1, …, km] in their domains,
      [⊢ t1 = k1 ⇒ … ⇒ tm = km ⇒ A], or the same with [¬A], according as
      [A] at those values computes to [⊤] or to [⊥] ({!Computation}). Atoms
      equal up to their entries are computed once.

    An atom whose instance computes to neither contributes nothing, so the
    facts are sound whatever the atoms say, and a search over them alone
    may still find a spurious model.

    The search refutes the premises with the negated goal, and an atom that
    occurs there with one sign only receives just the facts that conclude
    the opposite sign: a model may give the atom its own sign wherever no
    fact forces the other, since the first two families make exactly one
    assignment of its entries hold, so no refutation needs the rest, and
    they are not proved. *)

val normal : Computation.environment -> Computation.evaluator -> Conversion.conversion
(** [normal env evaluator p] is [⊢ p = q] for the normal form [q] of a
    closed proposition [p]: its computation by the evaluator, falsity being
    found through the negation, which computation alone cannot reach, and
    then the theory's simplifier, deciding the equations of constructors
    and the logical constants that remain. *)

val limit : int
(** The largest domain read from a bound, and the most assignments of one
    atom's entries; a larger bound or atom contributes no facts. *)

val facts : Computation.environment -> Tactics.goal -> Kernel.thm list -> Kernel.thm list
(** [facts env goal facts] are the theorems above for the entries bounded in
    the goal, its premises and the facts, in that order of discovery;
    [[]] when none is bounded or the natural numerals are unavailable. *)
