(** Backward chaining with unification over supplied hint rules.

    A {e hint rule} is a theorem [⊢ ∀xs. A1 ⇒ ... ⇒ An ⇒ B], a Horn clause.
    This is the search Coq's typeclass resolution performs for Diaframe's
    bi-abduction hints, and the one separation-logic automation performs
    over registered program contracts: resolve a goal against the
    conclusion of a rule, then resolve the premises, in order, against
    assumptions and other rules. The goal's undetermined variables are
    metavariables, fixed by unification as a premise closes; no library
    constant is named, so a library's own lemmas, passed in a rule section,
    are the registry.

    The goal is read as a conjunction of {e obligations}, below any
    existential quantifiers. Obligations are solved from left to right. One
    that no later obligation is needed to fix is solved at once and its choice
    kept: the first assumption, or else the first rule that applies, even
    when some of its ground premises are left residual, so a later rule
    that would close the obligation outright is not tried;
    one that cannot be solved yet because it mentions an undetermined
    variable waits for the others. An obligation is solved by

    - an assumption of the goal, or a chained fact, that unifies with it;
    - truth, a conjunction (each conjunct an obligation) or an existential
      (a new metavariable, then its body);
    - reflexivity, if it is an equation whose sides unify;
    - a rule whose conclusion unifies with it and whose premises are then
      solved in turn, to the depth bound. Of the rules that unify, the one
      that leaves the fewest undetermined variables in the obligation is tried
      first, and among equals the first in the order given, so that a rule
      which merely names an unknown is preferred to one which gives it a shape
      the search then has to complete. An obligation that repeats one being
      solved, up to renaming its undetermined variables, is not searched again;

    and otherwise, if it mentions no undetermined variable, it is {e residual},
    as it is when the depth bound stops its search:
    left as a subgoal of the same goal, for another method. The search is
    therefore a symbolic execution when the rules are program contracts, a
    frame inference when they are ownership extractions, and a mixture of the
    two when the postcondition of one contract is the precondition of the
    next. A goal one of whose obligations mentions undetermined variables that
    nothing fixes is not progressed, and the failure names that obligation.

    A rule is tried against an obligation only if the constants at the heads
    of their conclusions, and of the arguments of those, do not disagree, so
    that an obligation is not unified with every rule that shares its
    relation but not its shape.

    Nothing here is trusted: the search decides which rules to apply, then the
    theorem is built through the kernel from the final substitution. *)

(** [backchain ~depth rules goal] solves the obligations of the goal with the
    theorems [rules] as hint rules, in order of preference, returning one
    subgoal for each residual obligation. [depth] (default 1000) bounds how
    many rules may be applied along one chain of premises. [control] shares
    the enclosing request's budget, cancellation and trace. [dictionaries]
    lets a class-generic rule meet an instance's operations. [inhabitant]
    gives a witness nothing constrains; by default none is, and an existential
    left without a witness fails. Fails, naming the stuck obligation, when an
    obligation that mentions an undetermined variable cannot be solved. A
    rule that rests on hypotheses of the goal, as an instance of a locale's
    law does on the locale's assumptions, is still used at every instance of
    the type variables those hypotheses do not mention. *)
val backchain :
  ?depth:int -> ?control:Search_control.t -> ?dictionaries:Dictionary_matching.dictionaries ->
  ?inhabitant:(Kernel.simple_type -> Kernel.term option) -> Kernel.thm list -> Tactics.tactic
