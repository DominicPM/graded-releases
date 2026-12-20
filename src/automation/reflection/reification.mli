(** Reification of goal terms into a registered expression syntax.

    A checker computes on data, so a registration that decides claims about
    ordinary terms, such as a real inequality [0 < Δ x₁ … x₆], states its
    claim rules over the denotation of an expression,
    [∀e ρ. interpretation (e, …) ⇒ 0 < ⟦e⟧ ρ]. Reification finds the
    expression: it reads the goal's term back through the equations that
    give each constructor of the syntax its meaning, and proves that the
    denotation of the expression it builds is that term.

    A [certify] registration declares its reification by roles:

    - [term reify], and any number of [term reify_]…, the denotations
      [⟦·⟧ : E → R → α] or [E → α]: closed functions whose first argument
      is an expression of a syntax [E] and whose other argument, if any, is
      an environment. Several denotations read several syntaxes, as one of
      terms and one of lists of hypotheses about terms;
    - [fact meaning] or [fact meaning_]…, closed equations
      [∀x̄. ⟦C x̄⟧ ρ = r], one for each constructor [C] of a syntax, in
      the order they are tried, each a meaning of the denotation its left
      side applies. The arguments of [C] that are expressions occur on the
      right as their denotations [⟦x⟧' ρ], under any of the denotations,
      in the same environment; its other arguments are data. One meaning
      of a denotation, its atom meaning, may use the environment
      otherwise, as [⟦Var i⟧ ρ = ρ i] or [⟦Var i⟧ ρ = lookup ρ i] does,
      with a single argument [i]. A denotation without any meaning has its
      own defining equations as its meanings;
    - [term environment_empty] and [term environment_extend], optionally,
      the environment with no atoms and the one extending an environment by
      an atom in front, [ε : R] and [extend : α → R → R], with which an
      environment a claim rule leaves open is built.

    A term is read by the first meaning whose right side matches it, an
    expression argument matching any term, which is read in turn, and a
    data argument any closed term. A literal of a carrier that no right
    side matches as it stands is read by a meaning whose one argument is
    data, as [⟦Const c⟧ ρ = of_int c] is, at the literal of the same value
    of the argument's type, where the right side computes to the term. A
    term that is neither, whose head has a definition [c x̄ = b] visible
    from the goal that the term applies to all its arguments, is read
    through it, unless [b] there reads as nothing but an atom. Any other
    term is an atom, read by the atom meaning: where the environment is
    given, by matching the meaning's right side or as an atom of an
    environment written by [environment_extend]; where it is not, the atoms
    of all the terms reified together are numbered in order of appearance,
    from [0], as naturals, and the environment holding them is built.

    Nothing here is trusted: each meaning used is instantiated through the
    kernel, an atom's or a literal's meaning is computed by {!Computation}
    with the atoms as cutpoints, a definition is instantiated as it is
    stated, and the equation [⟦e⟧ ρ = t] is the congruence of those
    instances. The equations used keep their grades.
    No library declaration or syntax is named. *)

type t
(** A registration's denotations, meanings and environment constructors. *)

val of_entry : Reflection_registry.entry -> t option
(** The reification a registration declares, or [None] when it has no
    [reify] or [reify_]… term. Refuses, with {!Refusal.Refused}, one of the two
    environment constructors without the other. *)

val holes : t -> variables:Kernel.term list -> Kernel.term -> Kernel.term list
(** The subterms of a claim's conclusion, outermost and left to right, that
    apply a denotation to one of [variables] and the environment
    arguments: the terms reification must supply. *)

val generalise : t -> variables:Kernel.term list -> Kernel.term -> Kernel.term * (Kernel.term * Kernel.term) list
(** The conclusion with each of its {!holes} replaced by a fresh variable
    of its type, and the pairs of variable and hole: the shape that the
    goal must match outside the terms to be reified. *)

val solve :
  t -> Computation.environment -> Tactics.goal -> variables:Kernel.term list -> Kernel.term -> Kernel.term ->
  ((Kernel.term * Kernel.var) list * Kernel.thm) option
(** [solve r environment goal ~variables statement target]: values of
    [variables] and the theorem [⊢ statement' = target], where
    [statement'] is [statement] at those values, when [target] matches the
    {!generalise}d statement and each hole's term is reified: the
    expression a hole applies the denotation to is the expression its term
    reads as, and an environment the match leaves open is built from the
    atoms. [None] when the shapes do not match. Fails when a term cannot be
    reified or a variable is left unfixed. Cancellation and resource
    limits propagate. *)
