(** The [sat] method's route for registered fixed-width word equations and
    equalities of their zero observations.

    An equation at a carrier with a registered [bitvector] interface is first
    offered to the cheap registered calculations (Boolean-ring normalisation
    of the bitwise operations and closed evaluation), then to checked
    bitvector compilation, monitored native SAT search and kernel certificate
    replay ({!Reflective_bitvectors}), and last to certified computation.
    Focused word equalities at the same carrier are compiled with the
    conclusion as one premise system; no other premise is read, and no
    first-order equality reasoning is performed. Every result is certified
    against the original goal, including its signature, grade, hypotheses
    and variable context. *)

val prove : ?limit:int -> ?work:int -> ?facts:Kernel.thm list ->
  ?interfaces:Reflection_registry.t -> Computation.environment -> Tactics.goal ->
  (Kernel.thm, string) result
(** Prove one equation at a carrier selected by its registered [bitvector]
    interface: by reflexivity, by {!Bitwise.prove}, by evaluation, by one
    checked native attempt of {!Reflective_bitvectors.prove} through the
    interface instantiated at the carrier, and last by certified computation,
    in that order; an equation without registered operations goes to the
    native attempt alone. A numeral calculation missing its arithmetic proof
    laws is refused rather than expanded through the source definitions in
    unary, and failed native work is never repeated by the computation that
    follows it. The goal's premises and the supplied [facts] are its focused
    hypotheses; ambient named context is not searched. [work], when supplied,
    is a positive aggregate native/kernel allowance for the calculation,
    replacing the [work] field of {!Reflective_bitvectors.default_limits},
    and, unless [limit] is supplied, bounds the certified rewrites of its
    computation. Caller search/work limits and cancellation still apply; this
    option never replenishes them. Any other goal is offered, as a Boolean
    equality of two zero observations of words, to
    {!Reflective_bitvectors.prove_zero} through each interface registered at
    the types of its terms and its premises' terms in turn: the first proof
    is the result, a native candidate model ends the search, and otherwise
    the goal is refused. *)

val tactic : ?limit:int -> ?work:int -> ?facts:Kernel.thm list ->
  ?interfaces:Reflection_registry.t -> Computation.environment -> Tactics.tactic
(** Tactic form of {!prove}. *)

val has_equation : control:Search_control.t -> Reflection_registry.t ->
  Tactics.goal -> bool
(** Whether a universal, implication, negation or conjunction shell in the
    goal contains an equation at a carrier with a registered bitvector
    interface. This is a bounded routing query only; it constructs no evidence
    and grants no proof authority. *)
