(** Constructive decisions for propositional combinations of checked finite
    data observations. No library declaration names identify a Boolean. *)

val create : Syntax_context.t -> Computation.environment -> Tactics.goal ->
  Kernel.term -> Kernel.thm option
(** Create one request-local, memoised decision procedure. A successful call
    on [p] derives exactly [p ∨ ¬p] at [I], without hypotheses. Its context
    uses only the goal's variables and the variables of [p], including any
    explicitly available class dictionary. Logical combinations inherit
    decisions from their components. An atomic unary
    observation of a two-constructor enumeration, or equality between two
    such values, is decided using its checked cases theorem and visible
    computation/simplification equations. Ordinary equality also uses a
    registered decidable-equality reflection when its actual class dictionary
    resolves in the goal's scope. This reuses {!Literal_equality.find}, never
    a library name. Other atoms return [None].

    Case analysis replaces only the selected application arguments by kernel
    congruence; it does not substitute beneath unrelated binders. Metadata,
    intermediate equations and final theorems are checked against the actual
    signature, scope and grade. Each decided term and each case theorem is
    first bounded by {!Quotation_bounds.check}, nested at most 256 deep; a
    larger one is refused as a [sat] failure. Memoisation belongs only to
    this invocation; work, memory and cancellation share the computation
    environment's control. *)

val with_cases : cases:(Kernel.simple_type -> Kernel.thm option) ->
  Computation.environment -> Tactics.goal -> Kernel.term -> Kernel.thm option
(** The same constructive decision engine with explicit checked case evidence,
    without a theory lookup or decidable-equality instance search. Each supplied
    theorem must be a closed intuitionistic cover
    [forall x : ty. x = first ∨ x = second] with closed endpoints of [ty].
    Actual types, signature, grade, hypotheses and syntax bounds are checked
    before specialisation. Missing evidence refuses; callback exceptions and
    resource failures propagate. Case and decision caches are invocation-local.
    This supports scoped certificate adapters without retaining a theory. *)

val enumeration_cases : Syntax_context.t -> Kernel.simple_type -> Kernel.thm option
(** The registered cases theorem [forall x. x = first ∨ x = second] of a
    datatype with exactly two constructors, neither taking arguments,
    instantiated at the given type, when it holds at [I]; [None] for any
    other type. This is the case evidence {!create} uses. *)
