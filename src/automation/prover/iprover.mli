(** Intuitionistic proof search.

    The search is a sequent calculus with one formula on the right, run
    backwards from the goal.  Every rule it applies is a rule of
    intuitionistic logic, so a proof it finds is constructive and the
    theorem it returns is graded at [I] unless a premise it was handed asks
    for more: [iprover] is the tactic to reach for under a constructive
    bound, where {!Blast.blast} is refused.

    The propositional rules are Dyckhoff's contraction-free calculus, whose
    left rules for implication analyse the antecedent instead of
    duplicating the assumption, so the propositional part terminates.  A
    negation [¬b] is read as the implication [b ⇒ ⊥] throughout, so those
    same rules deal with it.  The quantifier rules introduce a parameter for
    a universal goal or an existential assumption, and a metavariable for a
    universal assumption or an existential goal, whose value unification
    fixes when a branch closes.  A universal assumption is instantiated at
    its whole quantifier prefix in one step, and those whose conclusion,
    or a conjunct of it, could be the goal are tried first, at the instance
    the goal makes of it: before all others, a conjunct whose antecedents
    the assumptions then settle.  An assumed equation between a variable
    and a term without it is used up by substitution, as
    {!Search.eliminable} says.  Since a type may be empty, a proof whose
    witness the search never fixed is no proof, and is refused.

    A universal that concludes a conjunction or an equivalence goal whole,
    with every antecedent settled by one assumption, proves it outright
    before the goal is taken apart ({!Instances.close_whole}).  An instance
    of a universal is not taken again where it, or an equal one, is already
    assumed, which would only put a copy of its case splits beside it under
    new parameters.  A search that has used about 20,000 steps without a
    proof reports a warning to the trace, and one that exhausts its budget
    says how far it went.

    Nothing here is trusted: the search only decides which rules to apply,
    and the theorem is built afterwards through the kernel. *)

open Kernel

(** {1 The tactic} *)

(** Prove the goal from its assumptions and the supplied theorems. [depth]
    defaults to 8 and bounds the number of choice steps along a branch
    (disjuncts, witnesses, universal instances and implication choices).
    At depth zero only deterministic rules apply. [control] shares the enclosing request’s work budget,
    cancellation predicate and trace sink. Failure to find a proof is distinct
    from cancellation or resource exhaustion. Without [control], each tactic
    invocation allocates a fresh budget. Kernel work during the tactic also
    polls the control for cancellation. *)
val iprover :
  ?depth:int -> ?control:Search_control.t -> ?dictionaries:Dictionary_matching.dictionaries ->
  ?inhabitant:(simple_type -> term option) -> thm list -> Tactics.tactic
(** The goal and the theorems are first put in the one form
    {!Search.canonical_forms} gives, so that a fact meets the goal up to
    eta, and, with [dictionaries], a class law meets an instance's operation
    whichever route of superclasses either reaches it by.  A witness the
    search leaves unfixed is given [inhabitant] of its type, by default a
    variable of the goal's context ({!Search.inhabit}). *)

(** {1 Lowering the grade of a classical proof} *)

(** The search steps {!lower} gives the intuitionistic search: enough for
    a proof from the few facts a classical proof used, and few beside the
    classical search's own. *)
val lowering_steps : int

(** [lower ths goal th] is a proof of [goal] from its assumptions and [ths]
    at a grade below that of [th], a proof of [goal] that a classical search
    found within the goal's bound, where {!iprover} finds one with
    {!lowering_steps} search steps, and [th] otherwise.  A classical search
    may reach a classical rule where a goal also has a proof that reaches
    none, so a caller whose proof's support exceeds that of the goal and of
    the facts it rests on, and which supplies those facts, lets the grade
    record only what the proof needs.  The steps are counted apart from
    [control]'s request ({!Search_control.detached}): the request has
    already met its budget with [th], so whether the goal is proved, and
    with what steps of the request, is as it would be without the
    attempt. *)
val lower :
  ?depth:int -> ?control:Search_control.t -> ?dictionaries:Dictionary_matching.dictionaries ->
  ?inhabitant:(simple_type -> term option) -> thm list -> Tactics.goal -> thm -> thm
