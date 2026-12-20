(** Inductive and coinductive relations, as derived definitional principles.

    A relation is given by rules [∀xs. prem ⇒ r ts], or [∀xs. r ts], whose
    conclusions apply a free variable [r] to all its arguments.  Premises
    may also be curried, [∀xs. A₁ ⇒ … ⇒ Aₙ ⇒ r ts]: the construction reads
    them as the one premise [A₁ ∧ … ∧ Aₙ], and the rule theorems are stated
    as written.  The typed
    presentation declares parameters explicitly, in the order in which the
    new constant takes them as its first arguments. Rule-local variables
    are bound by [∀]; {!Parser.parse_relation} inserts these quantifiers
    for free variables not listed as header parameters.
    The inductive relation is the least relation closed under the rules, and
    the coinductive relation the greatest consistent with them.  Each is
    introduced by a single term definition,

    {v
    c = λps as. ∀r. rules[r] ⇒ r as                         (inductive)
    c = λps as. ∃r. (∀bs. r bs ⇒ cases[r](bs)) ∧ r as       (coinductive)
    v}

    so both are conservative extensions at the support of their rules, and
    all their theorems are derived.  [cases[r](as)] is the disjunction over
    the rules of [∃xs. (as = ts) ∧ prem].  The relation may occur in a
    premise only positively: under conjunction, disjunction, the
    quantifiers, implication with a relation-free antecedent, and the
    monotone argument of a registered monotone operator.  Every registered
    container interface records the monotonicity of its universal predicate
    and relation lift, [⊢ ∀P Q v. (∀x. P x ⇒ Q x) ⇒ every P v ⇒ every Q v]
    and its analogue for related values, so a premise such as
    [List.all r ts] or [related r xs ys] is positive; the relation may be
    passed to the operator unapplied or under a lambda, and the rule
    theorems keep the form written.

    Several relations may be defined together, each over the rules of all,
    which may conclude any of them and use any of them in their premises.
    Each is the least (or greatest) relation of the simultaneous fixed
    point, introduced by its own term definition over every relation of the
    group,

    {v
    cⱼ = λps as. ∀r₁ … rₘ. rules[r̄] ⇒ rⱼ as                                (inductive)
    cⱼ = λps as. ∃r₁ … rₘ. (⋀ₖ ∀bs. rₖ bs ⇒ casesₖ[r̄](bs)) ∧ rⱼ as         (coinductive)
    v}

    so a group needs neither a sum of the relations' argument types nor a
    tag, and a relation alone is the group of one. *)

(** Declarations are transactional: failure restores the kernel signature.
    The records below are private so their metadata and theorems cannot be
    assembled inconsistently by callers. *)

open Kernel

(** {1 Relations} *)

(** Which fixed point the definition constructs. *)
type kind = Relation_spec.kind = Inductive | Coinductive

(** A relation and its theorems. *)
type t = private {
  kind : kind; (** Least or greatest fixed point. *)
  name : Ident.t;  (** The name of the constant. *)
  const : term;  (** The constant, applied to the parameters. *)
  params : term list;  (** The parameters, in their declared order. *)
  rules : thm list;  (** One theorem for each rule, in the order declared. *)
  named_rules : (string * thm) list;  (** Labelled introduction rules of this relation. *)
  rules_thm : thm;  (** Their conjunction. *)
  induct : thm;
      (** Induction, [∀r. rules[r] ⇒ ∀as. c as ⇒ r as], or coinduction,
          [∀r. (∀as. r as ⇒ cases[r](as)) ⇒ ∀as. r as ⇒ c as]. *)
  strong_induct : thm option;
      (** For an inductive relation, strong induction, in which each
          premise of a rule also states the membership of what it
          mentions: [∀r. rules'[r] ⇒ ∀as. c as ⇒ r as], where [rules'] is
          [rules] with each premise's occurrence [r us] read as
          [c us ∧ r us], the rules stated as written, each concluding
          [r ts]. In a group, as {!field-induct}, it quantifies a predicate
          for every relation. [None] for a coinductive relation, and for
          one from the lower-level entry points below, which serve
          constructions that never need it. *)
  cases : thm;  (** [∀as. c as ⇔ cases[c](as)]. *)
}

(** Relations defined together. In each relation of a group, [rules] are
    the rules that conclude it and [cases] has one case for each of them;
    [induct] quantifies a predicate for every relation of the group, in its
    order, assumes every rule, and concludes for the relation's own,
    [∀r₁ … rₘ. rules[r̄] ⇒ ∀as. cⱼ as ⇒ rⱼ as] (the coinduction dually). *)
type group = private {
  relations : t list;  (** The relations, in the order of the group. *)
  mutual_induct : thm;
      (** The joint principle, concluding for every relation at once:
          [∀r̄. rules[r̄] ⇒ (∀as. c₁ as ⇒ r₁ as) ∧ … ∧ (∀as. cₘ as ⇒ rₘ as)],
          or the joint coinduction
          [∀r̄. (⋀ₖ ∀bs. rₖ bs ⇒ casesₖ[r̄](bs)) ⇒ (∀as. r₁ as ⇒ c₁ as) ∧ …]. *)
}

(** [new_inductive_definition c rules] defines [c] as the least relation
    closed under [rules]. This lower-level entry point infers parameters from
    the other free variables of [rules], in their occurrence order. It serves
    packages whose relations are internal to a construction, so, unlike
    {!define}, it does not register the rules with the classical reasoner. *)
val new_inductive_definition : Environment.t -> Ident.t -> term -> t

(** [new_mutual_inductive_definition relations rules] defines, for each
    pair [(c, r)] of [relations], [c] as the relation [r] of the least
    relations closed under [rules] together. Every rule concludes one of the
    variables [r], each of which some rule concludes, and parameters are
    inferred as above. Like {!new_inductive_definition}, it serves
    constructions and does not register the rules. *)
val new_mutual_inductive_definition : Environment.t -> (Ident.t * term) list -> term -> group

(** The least relation closed under some rules, without a cases theorem. *)
type closure = private {
  closure_const : term;  (** The constant, applied to the parameters. *)
  closure_rules : thm list;  (** One theorem for each rule, in the order declared. *)
  closure_induct : thm;  (** Induction, as in {!t}. *)
}

(** [new_inductive_closure c rules] defines [c] exactly as
    {!new_inductive_definition} does, but derives only its rules and
    induction.  A construction that never takes a member apart, such as a
    datatype's set of representations, is spared the cases theorem, whose
    proof is the larger part of the work. *)
val new_inductive_closure : Environment.t -> Ident.t -> term -> closure

(** [new_mutual_inductive_closure relations rules] defines the least
    relations closed under [rules] together, as
    {!new_mutual_inductive_definition} does, and derives only their rules
    and inductions: one closure for each relation, in order, each with every
    rule of the group, in the order declared, and its own induction. *)
val new_mutual_inductive_closure : Environment.t -> (Ident.t * term) list -> term -> closure list

(** [new_coinductive_definition c rules] defines [c] as the greatest
    relation consistent with [rules], inferring parameters and leaving the
    reasoner unchanged as above. *)
val new_coinductive_definition : Environment.t -> Ident.t -> term -> t

(** Declare relations, defined together, from a typed presentation. Header
    parameters keep their declared order; every rule must conclude one of
    the declared relations, each of which some rule concludes, and use them
    only positively. The parameters lead with one dictionary for each class
    of the context, in order, and each constant is registered as taking
    them, so a later use supplies them from the type. The rules become
    unsafe introduction rules of the classical reasoner and each cases
    theorem an unsafe destruction rule. A name already declared or declared
    twice, or a type variable of the rules that a constant's type does not
    mention, is refused before anything is declared. The syntax front end
    is {!Parser.parse_relation}. *)
val define : Environment.t -> Relation_spec.t -> group

(** {1 Proof} *)

(** Reduce a goal [∀as. c as ⇒ p as] to the premises of the relation's
    induction theorem, one for each rule.  For a coinductive relation the
    goal is instead [∀as. p as ⇒ c as]. *)
val rule_induction_tactic : t -> Tactics.tactic
