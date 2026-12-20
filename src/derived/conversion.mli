(** Equality reasoning and conversions.  Nothing here is trusted: every
    theorem comes from the kernel's rules.

    The kernel's rules take an explicit variable context wherever they are
    handed fresh syntax.  The wrappers here use the free variables of that
    syntax, the smallest context over which it is well formed; the binary
    rules then take unions of contexts, as the paper's derived rules do. *)

open Kernel

(** A conversion takes a term [t] to a theorem [⊢ t = t']. *)
type conversion = term -> thm

(** What a traversal did at a term.  {!Unchanged} says the result is the
    term itself and no inference was made; a traversal keeps it so that the
    untouched part of a large term costs nothing, and builds a theorem only
    along the paths that changed.  {!Changed} carries [⊢ t = t'], which may
    still have [t'] equal to [t] where the proof rests on hypotheses. *)
type outcome = Unchanged | Changed of thm

(** The theorem [⊢ t = t'] an outcome stands for at [t]. *)
val outcome_theorem : term -> outcome -> thm

(** The term [t'] an outcome leaves at [t]. *)
val outcome_result : term -> outcome -> term

(** From [⊢ a = b] and an outcome at [b], the theorem from [a]. *)
val theorem_then : thm -> outcome -> thm

(** From an outcome at [a] and [⊢ b = c] at its result, the theorem from [a]. *)
val then_theorem : outcome -> thm -> thm

(** The outcome at [f x] of the outcomes at [f] and [x]. *)
val application_outcome : term -> term -> outcome -> outcome -> outcome

(** The outcome at [λv. b] of the outcome at [b].  [v] must not be free in
    the hypotheses of a changed body. *)
val abstraction_outcome : term -> outcome -> outcome

(** {1 Rules over the free variables of their syntax} *)

(** The rule Refl over the free variables of the term. *)
val reflexive : term -> thm

(** The rule Assume over the free variables of the proposition. *)
val assumption : term -> thm

(** The rule Beta over the free variables of the redex. *)
val beta_reduction : term -> thm

(** The rule Inst with the context computed from the substitution: the
    variables replaced leave the context and the free variables of the
    replacements enter it.  Substitutions are [(replacement, variable)]
    pairs. *)
val instantiate_theorem : (term * var) list -> thm -> thm

(** Add variables to the context of a theorem. *)
val weaken : term list -> thm -> thm

(** Instantiate a theorem's type variables and then its variables, by a
    substitution as matching builds it. *)
val instantiate_substitution : (term * var) list * (simple_type * type_variable) list -> thm -> thm

(** {1 Equality} *)

(** From [⊢ x = y] derive [⊢ f x = f y]. *)
val apply_to_term : term -> thm -> thm

(** From [⊢ f = g] derive [⊢ f x = g x]. *)
val apply_to_theorem : thm -> term -> thm

(** From [⊢ l = r] derive [⊢ r = l]. *)
val sym : thm -> thm

(** [⊢ t1 = t2] for alpha-equivalent terms. *)
val alpha : term -> term -> thm

(** From [G1 ⊢ p] and [G2 ⊢ q] derive [G1 ∪ (G2 − p) ⊢ q] when [p] is an
    actual hypothesis of the second theorem, compared up to alpha-equivalence.
    This cut retains both proofs' actual grades, contexts and dependencies.
    Otherwise return the original second theorem physically unchanged: unused
    evidence introduces no inference or additional requirements. *)
val cut_hypothesis : thm -> thm -> thm

(** Substitution of equals: from theorems [⊢ v_i = r_i] with variables
    [v_i] derive [⊢ t = t[r_1/v_1, ..., r_n/v_n]]. *)
val substitution_conversion : thm list -> conversion

(** Rewrite the conclusion of a theorem by {!substitution_conversion}. *)
val substitution_rule : thm list -> thm -> thm

(** {1 Conversions} *)

(** [⊢ (λx. b) t = b[t/x]] for any beta-redex. *)
val beta_conversion : conversion

(** Beta-reduce an iterated abstraction applied to its arguments. *)
val list_beta_conversion : conversion

(** Apply a conversion to the function part of an application. *)
val operator_conversion : conversion -> conversion

(** Apply a conversion to the argument of an application. *)
val operand_conversion : conversion -> conversion

(** Apply a conversion to the body of an abstraction. *)
val abstraction_conversion : conversion -> conversion

(** [⊢ t = t'] with [t'] the beta-normal form of [t]. Shared term nodes
    are normalised once using an explicit worklist. The traversal charges
    the active kernel work budget and a step of an allowance of its own,
    the default's, at each node, raising {!Search_control.Resource_limit}
    once its steps are spent, so an expanding input cannot run without
    bound.  Those steps are not a request's: no control is charged them, so
    a proof trace does not record them as the request's work. *)
val beta_normalise_conversion : conversion

(** {!beta_normalise_conversion} charging its steps to a request's
    control, within that request's allowance and cancellation. *)
val beta_normalise_within : Search_control.t -> conversion

(** Rewrite the conclusion of a theorem with a conversion. *)
val conversion_rule : conversion -> thm -> thm

(** Beta-normalise the conclusion of a theorem. *)
val beta_rule : thm -> thm

(** {1 Conversionals}

    Repeated conversions stop on alpha-equivalent results.  An optional
    request control shares cancellation and work limits; otherwise the
    default budget applies.  Recursive traversals charge a step at each
    level, so a cyclic or expanding rewrite system raises
    [Search_control.Resource_limit], which cannot trigger an alternative,
    once the steps are spent; a deep term, such as a long list, is
    traversed however deep it is. *)

(** The conversion [⊢ t = t]. *)
val all_conversion : conversion

(** The conversion that always fails. *)
val no_conversion : conversion

(** Apply two conversions in sequence. *)
val then_conversion : conversion -> conversion -> conversion

(** Apply the first conversion, or the second if the first fails. *)
val orelse_conversion : conversion -> conversion -> conversion

(** The first conversion of a list that succeeds. *)
val first_conversion : conversion list -> conversion

(** Apply every conversion of a list in sequence. *)
val every_conversion : conversion list -> conversion

(** Apply a conversion if it succeeds, and otherwise do nothing. *)
val try_conversion : conversion -> conversion

(** Apply a conversion repeatedly until it fails or leaves the term
    unchanged. *)
val repeat_conversion : ?control:Search_control.t -> conversion -> conversion

(** Apply a conversion, failing if it leaves the term unchanged. *)
val changed_conversion : conversion -> conversion

(** Apply a conversion to the immediate subterms. *)
val subterm_conversion : conversion -> conversion

(** Apply a conversion repeatedly to every subterm, bottom up.  Each term is
    finished before its parent, and what a rewrite produces is not visited
    again, so a redex the rewrite created below the point where it fired is
    left alone; {!redepth_conversion} is the one that goes back for it. *)
val depth_conversion : ?control:Search_control.t -> conversion -> conversion

(** Apply a conversion at the outermost subterms where it succeeds, once
    each, without looking inside what it produced.  This is the one pass to
    reach for when a conversion is to be applied under control rather than to
    exhaustion. *)
val once_depth_conversion : ?control:Search_control.t -> conversion -> conversion

(** Apply a conversion repeatedly to every subterm, bottom up, going back
    over whatever each rewrite produced. *)
val redepth_conversion : ?control:Search_control.t -> conversion -> conversion

(** Apply a conversion repeatedly to every subterm, top down, until nothing
    changes. *)
val top_depth_conversion : ?control:Search_control.t -> conversion -> conversion

(** Apply a conversion to the left operand of a binary operator.  The right
    operand is {!operand_conversion}. *)
val left_operand_conversion : conversion -> conversion

(** Apply a conversion to both operands of a binary operator. *)
val binary_operands_conversion : conversion -> conversion

(** Apply a conversion to the body of a binder. *)
val binder_conversion : conversion -> conversion
