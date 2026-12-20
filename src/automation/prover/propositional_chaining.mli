(** Structural proof of propositional entailments.

    The facts are taken apart once: a conjunction into its conjuncts, an
    implication used forwards as soon as its antecedent is known, an
    equivalence as its two implications, and a fact that meets its denial
    gives falsity at once. A goal is then proved by its structure: a
    conjunction by its conjuncts, an implication, a negation or an
    equivalence by assuming its antecedents, and a disjunction by one of
    its leaves that the facts give, or by eliminating a known disjunction
    each of whose leaves is a leaf of the goal or is refuted by the facts at
    once. Nested disjunctions and conjunctions are read as the lists of
    their leaves, so a formula meets any regrouping, reordering or
    repetition of its parts, and the units and absorbing constants of either
    connective, in time about linear in the formulas. An equation between
    terms is read either way round, and one between a term and itself
    holds.

    Where no such rule applies, a known implication or denial whose
    antecedent is a compound formula is used backwards, and a known
    disjunction whose leaves the goal and the facts settle is eliminated.
    Each fact is used so at most once along a branch, and a budget
    proportional to the size of the formulas bounds the whole proof, so a
    failure is cheap: nothing is chosen blindly.

    Only intuitionistic rules are used. A classical proof of falsity may
    also split on [q ∨ ¬q] where a goal disjunction has the leaves [q] and
    [¬q], or a fact is [¬¬q]; each such split leaves the hypothesis
    [q ∨ ¬q], which {!discharge_excluded} removes from a refutation, since
    [¬¬(q ∨ ¬q)] holds intuitionistically. Nothing here is trusted: the
    theorems are built by the kernel. *)

val entails : classical:bool -> control:Search_control.t -> Kernel.thm list -> Kernel.term ->
  (Kernel.thm * Kernel.term list) option
(** [entails ~classical ~control facts goal] proves [goal] from the
    hypotheses and conclusions of [facts], or gives [None] when the rules
    above do not prove it within their budget. With [classical], the proof
    may also rest on hypotheses [q ∨ ¬q], one for each formula [q] of the
    list returned with it. [control] is polled for cancellation; the search
    consumes none of its steps. *)

val discharge_excluded : Kernel.term list -> Kernel.thm -> Kernel.thm
(** [discharge_excluded qs th] removes from a refutation [th : Γ ⊢ ⊥] each
    hypothesis [q ∨ ¬q] for [q] in [qs]: from [Γ, q ⊢ ⊥] it derives
    [Γ ⊢ ¬q], so [Γ ⊢ q ∨ ¬q], and cuts that hypothesis. A formula whose
    excluded middle is no hypothesis is skipped. Raises [Invalid_argument]
    unless [th] concludes falsity. *)
