(** Proof steps shared by the generic container laws: discharging premises up
    to beta and eta conversion, and short intuitionistic searches over facts
    about opaque operations. *)

val discharge_premise : Kernel.thm -> Kernel.thm -> Kernel.thm
(** [discharge_premise law fact] discharges the first antecedent of [law] with
    [fact], whose conclusion may differ from it by beta and eta conversion. *)

val derive : ?depth:int -> ?opaque:Kernel.term list -> Kernel.thm list -> Kernel.term -> Kernel.thm
(** [derive facts goal] proves the beta-normal form of [goal] from [facts] by
    intuitionistic search at grade [I], returning [goal] itself. The facts are
    first made beta-normal, as the goal is, and split, under their quantifiers, into conjuncts and the two
    directions of propositional equations. Intended for short steps whose
    facts mention only opaque operations; [depth] bounds the search as in
    {!Iprover.iprover}. Each abstraction among [opaque], such as a composite
    container's contents, whose applications unfold to compound formulas,
    is searched as an opaque relation: its beta-normal applications are
    folded into applications of a fresh variable, and the proof is read
    back at the abstraction. *)

val derive_law : ?opaque:Kernel.term list -> Kernel.thm list -> Kernel.term -> Kernel.thm
(** [derive_law facts goal] is {!derive}, except that a goal that is a
    propositional equation under its quantifiers is proved one direction at
    a time. *)

val curried : Kernel.thm -> Kernel.thm
(** [curried fact] is [⊢ ∀xs ys. a1 ⇒ … ⇒ an ⇒ Q] from [fact], [⊢ ∀xs. P1 ⇒
    … ⇒ Pk ⇒ Q], for [a1 … an] the conjuncts of the antecedents under their
    existentials [ys], once beta-normal: the fact as a search meets its
    antecedents after taking an assumption's existentials apart, such as
    those a composite container's contents put over intermediate values. *)

val by_unfolding : Kernel.thm list -> Kernel.term -> Kernel.thm -> Kernel.thm
(** [by_unfolding rules expected theorem] proves [expected] from a theorem
    whose conclusion has the same normal form: rewriting with [rules] to a
    fixed point, then beta and eta reduction. With the laws that identify
    public operations with a container's, applied before any reduction, it
    states a container's law through the public operations. *)
