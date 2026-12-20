(** Goal-directed proof.

    A goal records its variable context, its assumptions, its conclusion,
    and the grade to which its proof is bounded.  A tactic that brings in a
    theorem or a witness whose grade exceeds that bound fails at once, so a
    classical lemma is rejected when it is used in a constructive proof, not
    after the proof is finished.  Tactics are not trusted: justifications
    produce theorems only through the kernel, and {!prove} and {!finalise}
    check the final theorem against the goal. *)

open Kernel

(** {1 Goals and tactics} *)

(** A goal: its variable context, its labelled assumptions, its conclusion,
    and the grade to which its proof is bounded.

    [ambient] holds labelled facts of an enclosing proof context that are
    not premises of the goal: a proof method runs on a goal whose [asl] are
    its premises and the facts chained into it, as in Isabelle, while the
    other facts in scope are set aside here. They may still be cited by
    name, and a theorem resting on them is still applicable, but no search
    or simplification consults them. Outside a method call it is empty. *)
type goal = { ctx : term list; asl : (string * thm) list; ambient : (string * thm) list; w : term; bound : World.t }

(** Names and types of the fixed variables available for dictionary resolution,
    in context order. Entries that are not variables are skipped. *)
val goal_scope : goal -> (string * simple_type) list

(** Total order on goals by their conclusions, labelled premises, labelled
    ambient facts, variable contexts and grade allowances. Theorems are
    compared by their logical content, including hypotheses, context and
    grade. Suitable for caching a tactic result against its complete goal. *)
val compare_goal : goal -> goal -> int

(** A justification builds the theorem for a goal from theorems for its
    subgoals. *)
type justification = thm list -> thm

(** Subgoals with the justification that combines their theorems. *)
type goalstate = goal list * justification

(** A tactic reduces a goal to subgoals. *)
type tactic = goal -> goalstate

(** A tactic parameterised by a theorem. *)
type thm_tactic = thm -> tactic

(** The theorem of a justification that expects exactly one; any other
    number is a bug in the tactic that built it, and raises
    {!Internal_error.Violated}. *)
val one_just : justification

(** The variables free in a list of assumptions, sorted without duplicates.
    The sets of recently queried lists are kept and found by physical
    identity, so a list extended at the front costs only its new entries.
    Collecting assumptions charges the active work budget. *)
val assumption_frees : (string * thm) list -> term list

(** The variables a goal already uses: its context and the variables free in
    its assumptions and conclusion, which a fresh variable must avoid.
    Collecting assumptions charges the active work budget. *)
val goal_frees : goal -> term list

(** The propositions a goal assumes: the hypotheses its assumptions and
    ambient facts rest on. *)
val goal_hypotheses : goal -> term list

(** A variant of a variable whose name no variable of the list has, whatever
    its type, so that a reader can tell the goal's variables apart. Collecting
    the avoided names charges the active work budget. *)
val readable_variant : term list -> term -> term

(** {1 Tacticals} *)

(** The tactic that leaves a goal unchanged. *)
val all_tac : tactic

(** The tactic that refuses every goal with {!Refusal.Refused}. *)
val no_tac : tactic

(** [then_ t1 t2] applies [t1], then [t2] to every resulting subgoal.
    Applying child tactics and reassembling their proofs charge the active
    work budget. *)
val then_ : tactic -> tactic -> tactic

(** [thenl t [t1; ...; tn]] applies [t], then [ti] to the [i]th resulting
    subgoal. Applying child tactics and reassembling their proofs charge the
    active work budget. *)
val thenl : tactic -> tactic list -> tactic

(** Apply the first tactic, or the second if it refuses the goal, raising
    {!Refusal.Refused}, {!Kernel.Refused} or [Failure] (see {!Refusal}).
    Cancellation, resource exhaustion and other exceptions propagate; an
    alternative cannot turn them into an ordinary proof failure. *)
val orelse : tactic -> tactic -> tactic

(** Infix {!then_}. *)
val ( >> ) : tactic -> tactic -> tactic

(** Infix {!thenl}. *)
val ( >>> ) : tactic -> tactic list -> tactic

(** Infix {!orelse}. *)
val ( <|> ) : tactic -> tactic -> tactic

(** Apply a tactic if it succeeds; if it refuses the goal, as for
    {!orelse}, leave the goal unchanged. Other exceptions propagate. *)
val try_ : tactic -> tactic

(** Apply a tactic, failing unless it moves the goal: it must close it, or
    split it, or leave a goal whose conclusion, context, grade allowance,
    labelled assumptions or ambient facts have changed. Theorems are
    compared by their conclusions, hypotheses, contexts and grades.
    {!repeat} has no such check of its own, so [repeat (changed t)] stops
    when a tactic returns the same goal; it does not detect longer cycles. *)
val changed : tactic -> tactic

(** Apply a tactic repeatedly until it refuses, as for {!orelse}.
    Cancellation and resource exhaustion propagate. Iteration and
    justification assembly use explicit stacks and charge the active work
    budget. See {!changed} for progress checks. *)
val repeat : tactic -> tactic

(** Apply a list of tactics in sequence. Iteration charges the active work
    budget. *)
val every : tactic list -> tactic

(** The first tactic of a list that does not refuse the goal, as for
    {!orelse}; {!no_tac}'s refusal when every one does. Trying alternatives
    charges the active work budget. *)
val first : tactic list -> tactic

(** Apply a tactic built from each element of a list, in sequence. Building
    the tactics is eager and charges the active work budget. *)
val map_every : ('a -> tactic) -> 'a list -> tactic

(** {1 Tactics} *)

(** Solve a goal with a theorem of the same conclusion, within the goal's
    grade. *)
val accept_tac : thm_tactic

(** [accept_as operation] is {!accept_tac} reporting its refusals as
    failures of [operation], the user-level step that supplied the theorem,
    such as a proof method or a declaration's proof obligation. *)
val accept_as : string -> thm_tactic

(** Rewrite the goal with a conversion, solving it if it becomes [⊤]. *)
val conv_tac : Conversion.conversion -> tactic

(** {!conv_tac} for the named operation: a rewrite the goal refuses, of a
    grade above its bound or resting on hypotheses it does not make, is
    refused under that name. *)
val conv_as : string -> Conversion.conversion -> tactic

(** Beta-normalise the goal. *)
val beta_tac : tactic

(** Rewrite the goal with theorems, the basic rewrites, beta-reduction and
    the one-point rule. *)
val rewrite_tac : ?control:Search_control.t -> thm list -> tactic

val subst_tac : ?control:Search_control.t -> thm list -> tactic
(** Apply each equality once along every matching path. Newly introduced
    subterms are not visited again, so expanding substitutions terminate. *)

(** Rewrite the goal with the given theorems only. *)
val pure_rewrite_tac : ?control:Search_control.t -> thm list -> tactic

(** Rewrite the goal as {!rewrite_tac} does, also with the assumptions, which
    come before the given theorems. The given theorems are indexed once, when
    the tactic is made, so the tactic applied to many goals indexes only each
    goal's assumptions. *)
val asm_rewrite_tac : ?control:Search_control.t -> thm list -> tactic

(** Solve [t = t] up to alpha-equivalence. Fails, saying which, when the goal
    is not an equation or its two sides differ. *)
val refl_tac : tactic

(** Split [p ∧ q] into [p] and [q]. *)
val conj_tac : tactic

(** Reduce [p ∨ q] to [p]. *)
val disj1_tac : tactic

(** Reduce [p ∨ q] to [q]. *)
val disj2_tac : tactic

(** Split [p ⇔ q] into [p ⇒ q] and [q ⇒ p]. *)
val eq_tac : tactic

(** Reduce [∀x. P x] to [P x'] for a given fresh variable [x'], which
    enters the context. *)
val x_gen_tac : term -> tactic

(** Reduce [∀x. P x] to [P x'] for a fresh variant [x'] of [x]. *)
val gen_tac : tactic

(** [rename_tac x x'] renames the goal's fixed variable [x] to [x'], a
    variable of the same type that neither the goal nor its premises and
    ambient facts mention, in its conclusion, its context and every
    premise; the subgoal's theorem is instantiated back at [x]. *)
val rename_tac : term -> term -> tactic

(** Add a theorem, within the goal's grade, as a labelled assumption. *)
val label_tac : string -> thm_tactic

(** Apply [label_tac] to the supplied facts in order. The last label is
    first in the resulting assumptions, and reconstruction cuts facts in
    reverse application order, just as successive {!label_tac} calls do. *)
val labels_tac : (string * thm) list -> tactic

(** Add a theorem, within the goal's grade, as an assumption. *)
val assume_tac : thm_tactic

(** Apply a theorem-tactic to the antecedent of an implication, or to the
    body of a negation, which leaves the goal [⊥]. *)
val disch_then : thm_tactic -> tactic

(** Move the antecedent of an implication or negation into the assumptions. *)
val disch_tac : tactic

(** Move an assumption back into the goal as an antecedent. *)
val undisch_tac : term -> tactic

(** From [⊢ p], within the goal's grade and over its variables, reduce the
    goal [q] to [p ⇒ q]. *)
val mp_tac : thm_tactic

(** Reduce [∃x. P x] to [P t] for a witness [t] over the goal's context and
    within its grade: a witness of a type lives in the context. *)
val exists_tac : term -> tactic

(** Reduce unique existence to existence and pairwise uniqueness. This never
    manufactures an inhabitant of a potentially empty type. *)
val unique_tac : tactic

(** Function extensionality, reducing [f = g] to [∀x. f x = g x]. *)
val fun_ext_tac : tactic

val induction_tac : thm -> tactic
(** Apply a checked principle of the form [∀P. premise P ⇒ ∀x. P x].
    Instantiation must conclude exactly the current universally quantified
    goal and respect its context and grade bound. *)

val induct_on : ?arbitrary:string list -> string list -> tactic -> tactic
(** Apply induction to named universal parameters, which lead the goal in
    the order given, keeping the others general
    and restoring their original order. A fixed parameter may also be used.
    Every assumption of the goal is reverted into a checked premise, so each
    case and induction hypothesis carries it; an [ambient] fact mentioning a
    generalised parameter is dropped from the subgoals, since it describes
    the parameter before induction. [arbitrary] additionally generalises the
    listed parameters in each induction hypothesis. Reconstruction
    specialises the result and supplies the original assumption proofs. The
    variable context is retained, including empty-type dependencies. *)

(** From [⊢ ∃x. P x], within the goal's grade and over its variables, add
    the assumption [P x'] for a given fresh [x']. *)
val x_choose_tac : term -> thm_tactic

(** From [⊢ ∃x. P x], add [P x'] for a fresh variant [x'] of [x]. *)
val choose_tac : thm_tactic

(** From [⊢ p ∨ q], within the goal's grade and over its variables, split
    into cases with the assumptions [p] and [q]. *)
val disj_cases_tac : thm_tactic

(** Solve any goal from [⊢ ⊥], within the goal's grade and over its
    variables. *)
val contr_tac : thm_tactic

(** From [⊢ ∀xs. a ⇒ b], reduce a goal matching [b] to the matching instance
    of [a], existentially quantifying the variables [b] does not determine. *)
val match_mp_tac : thm_tactic

(** Add a theorem as assumptions, splitting conjunctions, casing on
    disjunctions, and choosing witnesses for existentials. *)
val strip_assume_tac : thm_tactic

(** Remove the most recent assumption and apply a theorem-tactic to it. *)
val pop_assum : thm_tactic -> tactic

(** Apply a theorem-tactic to the first assumption for which it succeeds.
    Construct and try each tactic in order, charging the active work budget. *)
val first_assum : thm_tactic -> tactic

(** Apply a theorem-tactic to the first assumption for which it succeeds, and
    take that assumption out of the subgoals it leaves.  This is what makes a
    step over the assumptions terminate: what the step puts back is smaller
    than what it used.  The step itself still sees the assumption, so a
    theorem-tactic that checks hypotheses against the goal will take it.
    Trying candidates and removing the chosen fact charge the active work
    budget. *)
val first_x_assum : thm_tactic -> tactic

(** Apply a tactic built from the assumptions, which stay where they are.
    Collecting them charges the active work budget. *)
val assum_list : (thm list -> tactic) -> tactic

(** [subgoal_then p ttac] leaves [p] as a first subgoal, and applies [ttac]
    to [⊢ p] in a second where [p] is also assumed, so that a theorem-tactic
    which checks hypotheses against the goal will take it.  The proposition
    must be over the goal's context and within the goal's grade, so a lemma
    reaching past what the proof is allowed is refused where it is stated
    rather than where it is proved. *)
val subgoal_then : term -> thm_tactic -> tactic

(** Break down the goal: generalise, split a conjunction, or discharge and
    strip an antecedent. *)
val strip_tac : tactic

(** {1 Proving} *)

(** [mk_goal ~bound ~ctx w] is the goal [w] with its context extended by the
    free variables of [w]. The bound is always the caller's: a proof that
    reaches a rule above the grade it is meant to have is refused rather
    than silently raising the grade of what it proves. *)
val mk_goal : bound:World.t -> ?ctx:term list -> term -> goal

(** [joined_grade theorems] is the join of the theorems' grades, [I] for
    none: the bound of a goal that is to be proved from them alone, no
    stronger than they are. *)
val joined_grade : thm list -> World.t

(** [prove ~bound ~ctx w tac] proves [w] with [tac] and checks the result:
    its conclusion, that it has no hypotheses, that its context lies within
    the goal's, and that its grade lies within the bound. *)
val prove : bound:World.t -> ?ctx:term list -> term -> tactic -> thm

type finalisation_failure = Wrong_conclusion | Unexpected_hypotheses | Variables_outside_context | Excessive_grade

val finalisation_failure : goal -> thm -> finalisation_failure option
(** The existing finaliser's refusal, without catching exceptions. Work,
    cancellation and callback faults propagate; [None] grants no exemption
    from signature admission or the proof-state receiver. *)

val explain_finalisation_failure : finalisation_failure -> string
(** The unchanged native finalisation diagnostic. *)

(** Validate a reconstructed theorem against the original goal. *)
val finalise : goal -> thm -> thm

(** [admit_grade what g gr] fails, under [what], unless [gr] is within the
    goal's bound, saying that the grade exceeds it. *)
val admit_grade : string -> goal -> World.t -> unit

(** Whether a failure message is a refusal for grade, worded as
    {!admit_grade} words one: a step was found, but what it rests on is
    beyond the goal's bound.  A search that tries several engines in turn
    uses this to report such a refusal, which says the goal is provable at a
    greater grade, ahead of a later engine's plain failure. Scanning the
    message charges the active work budget. *)
val is_grade_refusal : string -> bool

(** A theorem's grade joined with the support of its conclusion, hypotheses
    and context: the least bound under which a goal may use it.  Instantiating
    the theorem can only raise this, so a search may discard a fact whose
    support is already beyond its goal's bound. *)
val support : thm -> World.t

(** Check a theorem's grade, including the support of its statement and
    context, against a goal before constructing a tactic result. *)
val admit : string -> goal -> thm -> unit
