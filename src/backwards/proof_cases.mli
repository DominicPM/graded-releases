(** Named branch metadata extracted from checked datatype principles. *)
val induction_cases : predicates:int -> Kernel.thm -> Proof_case.t list
(** Extract constructor names where available, otherwise numbered cases, and
    distinguish ordinary premises from occurrences of the induction predicate.
    Branches whose constructor names coincide are numbered instead, so the
    names are distinct. *)

val induction_cases_term : predicates:int -> Kernel.term -> Proof_case.t list
(** Inspect a proposition for presentation metadata only; this does not assert
    that it is an induction theorem or create a proof. Reading predicate and
    branch conjunction spines charges the active work budget. *)

val split_induction : control:Search_control.t -> predicates:int -> Kernel.thm -> Tactics.tactic
(** Split precisely the conjunction structure of the rule's branch premises.
    A predicate instantiated with a conjunction still denotes one branch.
    Reading its predicates polls [control] and charges the active work budget. *)

val cases : control:Search_control.t -> Kernel.thm -> string list * Tactics.tactic
(** Eliminate a checked disjunction, allowing existential parameters in each
    alternative. Constructor equalities supply branch names; other alternatives,
    and alternatives whose constructor names coincide, receive [case1],
    [case2], etc. by position. Every branch remains a proof obligation.
    Branch inspection and construction poll [control] and charge the active
    work budget. *)

val continuation : control:Search_control.t -> Kernel.thm -> int * Tactics.tactic
(** Eliminate a checked rule of the form [forall thesis. (forall xs. A =>
    thesis) => ... => thesis]. Validate that the result does not occur in any
    branch assumption. Specialise the rule and discharge every alternative by
    modus ponens; no theorem is inferred from branch metadata. Inspection and
    construction poll [control] and charge the active work budget. *)

val labels : string -> string list
(** The fact labels {!enter} introduces for a case of the given name. *)

val missing_prems_note : bound:(string -> bool) -> Ident.t -> string option
(** The diagnostic for a citation of [name.prems] that resolves to nothing
    although [bound name] holds for the case [name], that is, the case was
    entered but exposed no chained premise. It explains that the premises of
    a generalising induction remain in the goal, whether the induction
    generalised a variable given as [arbitrary:] or one quantified at the
    head of the statement, and how to introduce them.
    [None] for any other name. *)

val enter : control:Search_control.t -> case:Proof_case.t -> parameters:string list -> Tactics.tactic
(** Introduce a branch's universal parameters and premises using derived rules.
    Supplied parameter names must be distinct and fresh for the goal's
    context; a clash is rejected here rather than at a later claim. Validation
    and relabelling poll [control] and charge the active work budget.
    Only premises marked as induction hypotheses enter [name.IH]; all premises
    are available as [name.hyps]. Premises beyond the rule's own, which the
    instantiated predicate exposes (facts chained into an induction), are
    also available as [name.prems]. When the induction generalised
    variables ([arbitrary:]) the goal still quantifies them after the rule's
    premises; names beyond the rule's parameters then fix them, in order, and
    the premises beneath enter as [name.prems]. Without such names the goal
    keeps its quantifiers. As in Isabelle, all of them are also
    the current facts [this], replacing those current before. *)
