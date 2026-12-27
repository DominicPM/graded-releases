(** Small, deterministic natural-deduction refinement. There is no automated
    search: only binder introduction, theorem instantiation and premise lookup. *)
val close : ?dictionaries:Dictionary_matching.dictionaries -> control:Search_control.t -> Kernel.thm -> Tactics.tactic
(** Close a goal with an exported theorem. All resulting premises must already
    be available. Matching never changes a rigid parameter of either context.
    A beta-normal exported result can close an unreduced obligation; a checked
    conversion reconstructs the obligation's exact original conclusion.
    A theorem whose dictionaries reach the goal's along other routes of
    [dictionaries]' coercions, or through an instance's equations,
    concludes it as the coherence laws and those equations show: the whole
    conclusion is compared so before the goal is decomposed, and an
    introduced premise discharges an exported assumption that differs from
    it only so. *)

val refinements : ?dictionaries:Dictionary_matching.dictionaries -> control:Search_control.t -> Kernel.thm ->
  Tactics.goal -> Tactics.goalstate list
(** Find checked ways to discharge a whole goal or one of its conjuncts under
    universal parameters and premises. Returns at most two alternatives: two
    already establish ambiguity. Each closed part is validated immediately;
    residual obligations still require their own kernel proofs. *)

val conclusion : Proof_context.t -> Kernel.term -> Kernel.term
(** Present an obligation under the context's fixed parameters and available
    premises. Each leading universal binder is taken by the parameter of the
    same name and type, otherwise by the next unused parameter of its type;
    only variables introduced by [fix] qualify, never a defined or obtained
    one. A leading premise that is an available fact is dropped; a negation
    [¬p] counts as [p ⇒ ⊥]. This changes only the displayed/local obligation.
    {!close} and context export must still reconstruct the original theorem. *)
