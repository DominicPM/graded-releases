(** Conversions for quantifiers: the one-point rules, splitting a quantifier
    over a disjunction that fixes its variable, and vacuous quantifiers.
    All are intuitionistic.  Nothing here is trusted. *)

open Kernel

(** The one-point rule: [(∃x. x = a ∧ P) = P[a/x]] and
    [(∃x. a = x ∧ P) = P[a/x]], and without [P], [(∃x. x = a) = ⊤], for [x]
    not free in [a]. *)
val exists_equation_conversion : Conversion.conversion

(** The one-point rule for a universal.  Its body is read as binders and
    premises down to a conclusion, a premise as conjunctions and
    existentials over its leaves.  Where a leaf is [i = t] or [t = i], for
    [t] free of [i], [∀i. B] is the instance at [t], with every binder of
    [B], an existential's among them, universal and outermost and the
    other leaves as premises:
    [(∀i. (∃x. P x ∧ i = f x) ⇒ Q i) = (∀x. P x ⇒ Q (f x))].  Where such a
    leaf lies only in a disjunct of a premise, the universal is split on
    that disjunction instead:
    [(∀i. (i = a ∨ P i) ⇒ Q i) = (∀i. i = a ⇒ Q i) ∧ (∀i. P i ⇒ Q i)].
    Both are intuitionistic.  Fails on any other term. *)
val forall_equation_conversion : Conversion.conversion

(** Its dual: an existential whose body, under conjunctions and
    existentials, has a disjunction with a disjunct [x = t] or [t = x] for
    [t] free of the bound [x], is split on that disjunction, so that the
    one-point rule {!exists_equation_conversion} applies to a case:
    [(∃x. x = a ∨ P x) = (∃x. x = a) ∨ (∃x. P x)].  Intuitionistic.  Fails on
    any other term. *)
val exists_disjunction_conversion : Conversion.conversion

(** The one-point rule through nested existentials, dual to
    {!forall_equation_conversion}: where a leaf [i = t] or [t = i] of the body
    of [∃i. B], under its conjunctions and existentials, fixes [i] for [t] free
    of [i], every existential of [B] moves outermost and [i] is eliminated from
    the conjunction of the other leaves: [(∃v. ∃x. P x ∧ v = f x) = (∃x. P x)].
    Intuitionistic.  Fails on any other term. *)
val exists_leaf_conversion : Conversion.conversion

(** [exists_vacuous_conversion w] proves [(∃x. P) = P] for [x] not free in [P],
    with [w], an element of [x]'s type, as the witness: types may be empty,
    so the rule needs one.  Fails on any other term. *)
val exists_vacuous_conversion : term -> Conversion.conversion

(** [forall_vacuous_conversion w] proves [(∀x. P) = P] for [x] not free in [P],
    instantiating at [w], an element of [x]'s type.  Fails on any other
    term. *)
val forall_vacuous_conversion : term -> Conversion.conversion
