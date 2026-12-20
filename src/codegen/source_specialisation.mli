(** Kernel-proved substitution of closed registered dictionary prefixes.
    This neither unfolds helper bodies beyond their actual selected equation
    nor grants call, callback, recursion or target execution authority. *)
type t
type receipt

type views

val views : ?control:Graded.Search_control.t -> Graded.Theory.t -> views
(** Index closed interpreted aliases by their declared source head. *)

val view_prefixes : ?control:Graded.Search_control.t -> views -> Graded.Kernel.term ->
  (string * Graded.Kernel.term * Graded.Kernel.term list) list
(** Candidate alias name, exact applied prefix and remaining operands, in
    longest-prefix then canonical-name order. This is syntactic discovery;
    [specialise_view] must still admit and retain each candidate's evidence. *)

val create : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?implementations:Equation_bundle.selection -> contexts:Graded.Theory.t list ->
  Graded.Theory.t -> t
val specialise : t -> Graded.Kernel.term -> (receipt, Problem.t list) result
(** The supplied source call is an actual helper applied to exactly all its
    declared leading dictionaries. Each dictionary is a closed registered
    instance. A single variable equation requires no unused quantifiers
    and no helper self-use. Remaining inputs may be values of datatypes,
    whose fields may hold functions, or first-order callables, and the
    result is a value of a datatype, which may hold functions; no input or
    result holds a proposition. Callable-input equations
    must already be saturated; their right sides are not beta-normalised.
    Missing parameters are supplied from the actual source function signature
    by checked application and right-side beta conversion, with fresh binders.
    The original right side is scanned through lambdas for self-use before any
    beta reduction, so a dead self-call cannot acquire execution authority.
    Preserve the actual original selection; explicit choices never fall back.
    Only kernel application, beta and substitution are performed, without
    dispatch or nested helper contraction. This still grants no execution or
    native callable/partial-application representation authority.

    An unconditional family of pattern equations, or a single equation
    matching a pattern such as a tuple, may instead be specialised without
    reducing its bodies. Each clause retains exactly its pattern
    quantifiers, including potentially empty types. Recursive self-calls must
    be saturated and retain the same dictionary prefix; self-use in beta
    redexes is refused so strict evaluation cannot be erased. Structural
    recursion, coverage, callable representations and execution remain
    separate checks.

    Instance code equations registered at exactly the call's dictionaries
    are its source there, ahead of every other presentation, taken as they
    are under the same clause and recursion checks; a failure to specialise
    them never falls back. *)

val specialise_view : t -> string -> (receipt, Problem.t list) result
(** Resolve a visible checked definition view and reconstruct the selected
    source equation after substituting its closed fixed parameters. Any
    declared dictionary prefix still requires registered instance evidence;
    other fixed terms must be closed registered dictionaries, fully saturated
    datatype-constructor values, or named functions with a selected source
    equation in the current signature and world. This avoids discarding
    evaluation of an arbitrary fixed expression under strict execution. Both
    function source choices and dictionary registrations retain receipts.
    Those receipts do not establish native representation or termination.
    The receipt does not establish that the fixed values, remaining calls,
    recursive equations or native representation are executable. *)

val prefix : Graded.Theory.t -> Graded.Kernel.term ->
  (Graded.Kernel.term * Graded.Kernel.term list) option
(** Split an application spine [f D₁ … Dₖ a₁ … aₙ] whose head constant
    declares [k ≥ 1] leading dictionaries, the first [k] arguments all
    closed, into the call [f D₁ … Dₖ] and the remaining arguments. This is
    only the shape of a candidate, the same for every consumer: {!specialise}
    alone admits it. *)

val call : receipt -> Graded.Kernel.term
val source : receipt -> Source_selection.receipt
val dictionaries : receipt -> Source_dictionary.receipt list
val entry : receipt -> Equation_bundle.entry
val view : receipt -> string option
(** The canonical visible view whose fixed values were specialised, if any. *)

val callbacks : receipt -> Source_selection.receipt list
(** Original source choices for fixed named-function values. *)

val validate : t -> receipt -> (unit, Problem.t list) result
(** Reconstruct the specialisation under the current selection, signature,
    world and retained contexts. Cancellation and resource failures propagate. *)
