(** A classical tableau prover.

    The goal is denied and put on a branch together with the assumptions,
    and the search closes every branch that one can be split into.  The
    rules are the usual signed ones: those that decompose a formula in
    place, those that split the branch in two, those that introduce a
    parameter for an existential, and those that add a fresh instance of a
    universal, whose metavariable unification fixes when a branch closes.  A
    branch closes on a formula and the negation of one it unifies with, or
    on a denied reflexivity.  An equation between a variable and a term
    without it is used up by substitution, as {!Search.eliminable} says.

    Decomposing and splitting make the formulae on a branch strictly
    smaller, so they cannot go on for ever and the search commits to them;
    only fresh instances of a universal can, and those are what the depth
    bounds.  An instance instantiates a universal's whole quantifier prefix
    and costs one step, and which universal to instantiate is a choice the
    search backtracks over.  The universals among the supplied theorems are
    kept off the branch, and one is instantiated only while one of its
    atoms unifies with an atom on the branch ({!Search.connects}), so the
    rules that have nothing to do with the goal cost nothing.  The
    rules of the classical reasoner among them are used as Isabelle's uses
    them: an introduction rule by resolution with what the branch denies,
    only where its conclusion meets a denied formula, and an elimination or
    destruction rule only on a formula its major premise matches.

    The reasoning is classical, and the grade says so where the proof needs
    it.  Turning a refutation back into a proof is {!Schemas.reductio}, at
    [C] unless the denial was not used or the proposition is stable, as are
    the rules that take [¬¬p] to [p] or [¬(p ∧ q)] to a split.  But the
    goal's universal, implicational and negative structure is stripped by
    the intuitionistic right rules before anything is denied, so a goal that
    ends in a denial — [(∀x. ¬P x) ⇒ ¬(∃x. P x)], say — may be proved
    without reaching a classical rule at all, and stands at [I].  Where one
    is reached, the refutation still says which facts a proof needs, and
    the intuitionistic search of {!Iprover.iprover} looks for a
    constructive proof from those alone.  Under a bound below [C], only
    where it finds none is the classical proof refused for its grade; under
    one admitting [C], a proof it finds with steps of its own replaces the
    classical one where its grade is lower ({!Iprover.lower}), so that a
    statement bounded at [C] whose proof needs no classical rule is
    recorded at the grade it needs.

    A goal left as a proposition variable, free in no rule and in no
    assumption but the clauses [∀xs. a₁ ⇒ … ⇒ aₙ ⇒ thesis] that conclude
    it, as the thesis of an [obtain] is, is denied as the disjunction of
    the clauses' existentials [∃xs. a₁ ∧ … ∧ aₙ], and with no clause it is
    [⊥] ({!Thesis}); the clauses leave the branch.  A fact concluding such
    an existential then closes its denial at the instance it makes.

    A denied conjunction or equivalence that a single universal concludes
    whole, with its antecedents settled by the branch, closes the branch at
    once ({!Instances.close_whole}); split first, it would leave a branch
    for each part, and the universal would be instantiated afresh on every
    one.  An introduction rule whose conclusion is such a formula is used
    in the same way.

    An implication on the branch splits into the branch that
    concludes its consequent and the branch that denies its antecedent, and
    the consequent's is refuted first when the goal's denial meets it, an
    atom or a quantified formula, so that the variables it fixes are not
    guessed from the antecedent.  An equivalence splits into the branch
    where both sides hold and the branch where both are denied, and the
    latter is refuted first when a formula on the branch states a side, an
    atom, and no denial meets either, so that the instance is the one
    stated.  An instance carried through its antecedents
    passes over those that nothing matches yet, as {!Iprover.iprover} does,
    and matches the others together.

    A search that has used about 20,000 steps without a proof reports a
    warning to the trace, and one that exhausts its budget says how far it
    went and how many instances of universal facts it took.

    Nothing here is trusted: the search decides which rules to apply, and
    the theorem is built afterwards through the kernel. *)

open Kernel

(** {1 The tactic} *)

(** Prove the goal from its assumptions and the supplied theorems. [depth]
    defaults to 8 and bounds rounds of universal instantiation along a branch.
    At depth zero the search is propositional. [control] shares the enclosing request’s work budget,
    cancellation predicate and trace sink. Failure to find a proof is distinct
    from cancellation or resource exhaustion. Without [control], each tactic
    invocation allocates a fresh budget. Kernel work during the tactic also
    polls the control for cancellation. Those of the supplied theorems
    that are among [introductions] (none by default) are introduction rules,
    used only backwards on a denial, and those among [eliminations] (none by
    default) are elimination or destruction rules, used only on a formula
    their major premise matches. *)
val blast :
  ?depth:int -> ?control:Search_control.t -> ?dictionaries:Dictionary_matching.dictionaries -> ?introductions:thm list ->
  ?eliminations:thm list -> ?inhabitant:(simple_type -> term option) -> thm list -> Tactics.tactic
(** The goal and the theorems are first put in the one form
    {!Search.canonical_forms} gives, as {!Iprover.iprover} does.  A witness
    the refutation leaves unfixed is given [inhabitant] of its type, by
    default a variable of the goal's context ({!Search.inhabit}). *)

(** {1 Matching a rule against the branch} *)

(** [may_meet pattern formula]: whether a formula of a rule, [pattern], could
    unify with [formula] of the branch, once [resolve] (by default the
    identity) has replaced the outermost metavariables of [formula] and of
    each formula it denies.  Past the denials both begin with, they cannot
    only where both are applications of constants and the two constants
    differ; a head that is a variable, a metavariable among them, rules
    nothing out.  The search asks this before it takes an instance of a
    reasoner's rule, at fresh type variables, to resolve with a formula. *)
val may_meet : ?resolve:(term -> term) -> term -> term -> bool
