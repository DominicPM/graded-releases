(** Instances of the kernel's thirteen foundational schemas.  Each instance
    carries the grade of its schema joined with the support of the syntax
    supplied, so a proof that uses, say, excluded middle records [C]. *)

open Kernel

(** {1 The schemas} *)

(** The foundational schema of the given name, as recorded in
    {!Kernel.Signature.initial}; raises [Not_found] for any other name. *)
val the_axiom : string -> thm

(** [⊢ ∀t. (λx. t x) = t], at [I]. *)
val eta_ax : thm

(** Unique choice, at [I]. *)
val unique_choice_ax : thm

(** Induction for the natural numbers object, at [I]. *)
val nat_induction_ax : thm

(** Unique primitive recursion into any type, at [I]. *)
val nat_recursion_ax : thm

(** The Kreisel–Putnam axiom, at [Kp]. *)
val kreisel_putnam_ax : thm

(** Weak excluded middle, at [W]. *)
val wlem_ax : thm

(** Prelinearity, at [D]. *)
val prelinearity_ax : thm

(** The axiom of Smetanich's logic, at [Sm]. *)
val smetanich_ax : thm

(** Excluded middle, at [C]. *)
val lem_ax : thm

(** Countable choice, at [I+Cc]. *)
val countable_choice_ax : thm

(** Dependent choice, at [I+Dc]. *)
val dependent_choice_ax : thm

(** The Boolean prime ideal theorem in predicate form, at [C+BPI]. *)
val boolean_prime_ideal_ax : thm

(** Unrestricted relational choice, at [Ch]. *)
val choice_ax : thm

(** {1 Instances} *)

(** [⊢ (λx. t x) = t], at [I]. *)
val eta : term -> thm

(** Unique choice for a relation [r : α → β → prop], at [I]. *)
val unique_choice : term -> thm

(** Relational choice for a relation [r : α → β → prop], at [Ch]. *)
val choice : term -> thm

(** [⊢ p ∨ ¬p], at [C]. *)
val lem : term -> thm

(** [⊢ ¬p ∨ ¬¬p], at [W]. *)
val wlem : term -> thm

(** [⊢ (p ⇒ q) ∨ (q ⇒ p)], at [D]. *)
val prelinearity : term -> term -> thm

(** [⊢ (¬p ⇒ q ∨ r) ⇒ (¬p ⇒ q) ∨ (¬p ⇒ r)], at [Kp]. *)
val kreisel_putnam : term -> term -> term -> thm

(** [⊢ p ∨ (p ⇒ q) ∨ ¬q], at [Sm]. *)
val smetanich : term -> term -> thm

(** Countable choice for a relation [r : nat → α → prop], at [I+Cc]. *)
val countable_choice : term -> thm

(** Dependent choice for a relation [r : α → α → prop], at [I+Dc]. *)
val dependent_choice : term -> thm

(** [boolean_prime_ideal zero one meet join complement filter] is the Boolean
    prime ideal implication for those operations and filter on one type, at
    [C+BPI].  The Boolean-algebra laws and proper-filter conditions form its
    antecedent, which the caller must prove. *)
val boolean_prime_ideal : term -> term -> term -> term -> term -> term -> thm

(** Induction for a predicate on [nat], at [I]. *)
val nat_induction : term -> thm

(** [nat_recursion a s] is
    [⊢ ∃!f. f Zero = a ∧ ∀n. f (Suc n) = s n (f n)], at [I]. *)
val nat_recursion : term -> term -> thm

(** {1 Derived principles} *)

(** [¬¬p ⊢ p] without the excluded middle, where the shape of [p] gives
    it: truth, falsity, a negation, a conjunction or equivalence of stable
    propositions, or an implication or universal concluding one. A part of
    any other shape, or one whose own parts are not all stable, is stable
    where [decided] gives a proof of it or its negation, [⊢ q ∨ ¬q], at the
    grade of that proof. [None] otherwise. *)
val stable : ?decided:(term -> thm option) -> term -> thm option

(** [stable_cases p restored th] derives [G ⊢ q] from [th : G, p ∨ ¬p ⊢ q]
    and [restored : ¬¬q ⊢ q], as {!stable} gives it, at the grade of [th]
    and [restored]: [¬¬(p ∨ ¬p)] holds intuitionistically, so a stable
    conclusion follows from cases on any proposition. *)
val stable_cases : term -> thm -> thm -> thm

(** Reductio: from [G, ¬p ⊢ ⊥] derive [G ⊢ p], with the excluded middle
    only where it is needed. Where [¬p] is not a hypothesis of the premise,
    [p] follows from falsity, and where [p] is {!stable} by its shape, from
    [¬¬p]; either stands at the premise's grade. Otherwise the result is at
    the join of the premise's grade with [C]. *)
val reductio : term -> thm -> thm

(** n-ary unique choice: [unique_skolem [v1; ...; vn] th] derives
    [⊢ ∃!f. ∀v1 ... vn. P[f v1 ... vn / y]] from
    [th : ⊢ ∀v1 ... vn. ∃!y. P], at the grade of [th]. With variables, a premise that is not beta-normal is
    normalised first, so [P] is then its beta-normal form. *)
val unique_skolem : term list -> thm -> thm

(** n-ary choice: [skolem [v1; ...; vn] th] derives
    [⊢ ∃f. ∀v1 ... vn. P[f v1 ... vn / y]] from [th : ⊢ ∀v1 ... vn. ∃y. P],
    at the grade of [th] joined with [Ch]. With variables, a premise that is
    not beta-normal is normalised first, as for {!unique_skolem}.

    [Ch] is a separate top of the lattice, so a Skolem function costs
    everything a grade was recording and cannot be undone.  Two cheaper
    routes come first: where the existential is unique {!unique_skolem}
    does the same work at the grade of its premise, and where it stands
    under no variables at all this is the identity, leaving
    {!Logic.choose} to introduce the witness at [I]. *)
val skolem : term list -> thm -> thm
