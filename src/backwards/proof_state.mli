(** Persistent, explicitly scoped proof editing. An empty goal list is not a
    theorem: {!finish} reconstructs and validates an abstract {!Kernel.thm}. *)
type t

type validation
(** A bounded, domain-safe cache of signature checks for shared immutable
    fact-list tails. It carries no proof authority. *)

val validation : Kernel.signature -> validation
(** Make a cache bound to this exact signature. *)

val start : ?validation:validation -> Kernel.signature -> Tactics.goal -> t
(** A state whose one pending obligation is the goal itself, which is also the
    original obligation {!finish} checks against. The goal must lie within the
    signature, including every premise and ambient fact, as every later
    subgoal must. A supplied cache must have been created for the same
    signature object; otherwise [Invalid_argument] is raised. *)

val start_beside : t -> Tactics.goal -> t
(** [start_beside state] starts states as {!start} does, under the signature
    of [state] and sharing its cache, so that facts it has validated are not
    validated again. The function keeps nothing else of [state]. *)

val goals : t -> Tactics.goal list
(** The pending obligations, the focused one first. Constructing the view
    charges the active work budget. *)

val cases : t -> string option list
(** Pending case labels, in the same order as {!goals}. Constructing the view
    charges the active work budget. *)

val deferred : t -> int list
(** Zero-based indices of deferred presumption obligations in {!goals}.
    Constructing the view charges the active work budget. *)

val refinement : t -> Tactics.goalstate
(** Pending subgoals and their untrusted reconstruction. Callers embedding a
    partial proof must validate the reconstruction against the original goal;
    this accessor does not certify either the goals or the justification.
    The reconstruction takes one theorem for each goal, in order; another
    number is a defect of its caller and raises {!Internal_error.Violated}.
    Reconstruction charges the active work budget for each refinement. *)

val name_goals : Proof_case.t list -> t -> t
(** Name a prefix of pending branches, the ones a rule has just produced, each
    as a case of its own. A name may repeat only over adjacent branches,
    which form a group, as the completed instances of one equation do:
    {!case} and {!focus} find the first pending branch of a name, so each
    selection of the group's name finds its next unfinished member. One an
    older pending branch also has shadows it, so a nested case analysis may
    reuse its enclosing analysis's names. Names are presentation metadata, not
    evidence that a branch has been proved. Assignment charges the active
    work budget. *)

val case : string -> t -> Proof_case.t
(** Presentation metadata for a pending branch. Lookup charges the active
    work budget. *)

val focus : string -> t -> t
(** Focus a pending named branch, preserving reconstruction order. Completed
    branches cannot be focused again. Lookup and reordering charge the active
    work budget. *)

val apply : ?origin:Source.range -> Tactics.tactic -> t -> t
(** Refine the first pending obligation, made at [origin] in the source
    where it has one, which {!finish} names if the refinement's
    justification refuses. Its subgoals take its place, in
    order, keeping its scope and priority, and its case metadata when there
    is exactly one. Checking subgoals charges the active work budget. Failure
    leaves the persistent state unchanged. *)

val apply_all : ?origin:Source.range -> Tactics.tactic -> t -> t
(** Refine every pending obligation in its own context, as {!apply} does. Preserve their order,
    scopes, deferred priorities and reconstruction.
    Each obligation and its subgoals charge the active work budget. Failure
    leaves the original persistent state unchanged. *)

val defer : ?origin:Source.range -> ?hidden:string list -> Tactics.tactic -> t -> t
(** Apply a transformation, made at [origin] as for {!apply}, producing exactly a main goal and a presumption
    goal. Keep the main goal's case identity. A presumption made inside a
    named case belongs to that case: it follows the case's other obligations
    and remains selectable wherever they are. Otherwise it is appended after
    every existing obligation. The [hidden] labels, typically the
    presumption's own names, are never recovered into the presumption's goal.
    Locating the presumption's place charges the active work budget.
    Completion must reconstruct both proofs. A transformation producing any
    other number of goals is a defect of its caller, and raises
    {!Internal_error.Violated}. *)

val hidden : t -> string list
(** Labels the first pending obligation must not recover from an enclosing
    context, such as a presumption's names in its own deferred obligation. *)

exception Unmatched
(** Raised by {!refine_unique} when no pending obligation admits any of the
    refinements, so that its caller can say what was offered and what was
    open. *)

val refine_unique : ?origin:Source.range -> (Tactics.goal -> Tactics.goalstate list) -> t -> t
(** Apply the unique compatible refinement, made at [origin] as for {!apply}, preserving reconstruction order.
    When the first obligation belongs to a named case, selection is restricted
    to that case's obligations, including its presumptions. Zero candidates,
    or several that are not all alpha-equivalent obligations, fail without
    changing the persistent state; among alpha-equivalent obligations the
    first pending one is discharged. Equivalence compares premises and
    ambient facts separately, including their labels and each theorem's
    hypotheses, variable context and grade.
    Likewise, alternatives within one
    obligation that leave the same obligations, as either half of [p ∧ p]
    does, count as one. Immediate claims
    take precedence over deferred presumptions when both match. Presumptions
    are considered in introduction order; their own subgoals still require a
    unique compatible refinement. Candidate discovery and comparison charge
    the active work budget. No candidate at all, while obligations are
    pending, raises {!Unmatched}. *)

type unfinished =
  | Unsolved
      (** Obligations remain: the proof's text has not proved its claim. *)
  | Unjustified of { origin : Source.range option; reason : string }
      (** Every obligation was discharged, but the reconstruction was
          refused for [reason]. With an [origin], the justification of the
          refinement made there refused: a method may check what it was
          given, such as the context of an instantiated fact, only as it
          justifies its refinement. With none, the theorem reconstructed
          does not meet the original obligation or lies outside its
          signature, as a forged justification's does. *)

val finish : t -> (Kernel.thm, unfinished) result
(** Reconstruct the proof and check its conclusion, hypotheses, variable
    context, grade and nominal signature against the original obligation.
    A forged tactic justification is {!Unjustified}. *)

val unsolved : string
(** ["proof: unsolved goals"], the refusal of a proof that leaves
    obligations. *)

val theorem : t -> Kernel.thm
(** The theorem {!finish} reconstructs, for a caller that reports no
    source position: {!Unsolved} is refused with {!unsolved} and
    {!Unjustified} with its reason. *)

val certify : Kernel.signature -> Tactics.goal -> operation:string -> Kernel.thm -> Kernel.thm
(** Check a theorem against a goal exactly as {!finish} checks a proof: the
    one-step proof that accepts the theorem, its refusals reported in the
    name of [operation]. *)

type certificate_failure = Foreign_declarations | Excessive_support | Invalid_result of Tactics.finalisation_failure

val explain_certificate_failure : certificate_failure -> string

val try_certify : Kernel.signature -> Tactics.goal -> operation:string -> Kernel.thm ->
  (Kernel.thm, certificate_failure) result
(** Receive an optional alpha-exact certificate with typed expected refusals.
    First validate the actual owner goal, then the theorem's whole nominal
    certificate, support bound and unchanged native finalisation predicate.
    A valid candidate goes through the same one-step proof-state receiver as
    {!certify}. Unlike {!certify}, eta-only goal adaptation is not an exact hit.
    No [Failure] or other exception is caught: invalid owner goals, ancestor
    poll faults, work exhaustion and cancellation keep their original meaning.
    This is an untrusted receiver utility, not a kernel rule or source replay
    eligibility decision. *)
