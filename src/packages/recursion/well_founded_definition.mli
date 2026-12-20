(** Conservative well-founded recursion, backed by checked source theorems.

    The certificates are the prelude's: [Prelude.Recursion], with
    [Prelude.WellFounded] and [Prelude.UniqueChoice], which every theory
    outside the prelude has without importing it; the arguments are tupled
    by the [tuple] module the caller supplies, whose laws are the
    bootstrap product theory's. No library is silently loaded and no inhabitant of the
    result type is manufactured. *)
type analysis
(** An immutable, validated presentation, compiled to its case tree and its
    recursive calls, before any order is chosen. Analysis does not extend a
    signature, register rules, or reserve names. *)

type prepared
(** An analysis with the order its calls decrease along, and the
    termination obligation that order incurs. Preparation is likewise read
    only. *)

type result = {
  equations : Kernel.thm;
  simps : Kernel.thm list;
  induction : Kernel.thm;
  cases : Kernel.thm;
  case_names : string list;
  unique : Kernel.thm;
}
(** Checked public certificates: the completed equations; the simplifier's
    share of them, which is all of them when the equations match a
    constructor and none for a single equation over variables; the
    functional induction and case rules, as {!Definition.function_}
    describes them, with the names of their cases; and uniqueness, that any
    function satisfying the completed equations is the constant. *)

val analyse : Environment.t -> ?control:Search_control.t ->
  ?resolve:(hole:Kernel.simple_type -> Kernel.simple_type -> Datatype_registry.nesting) -> tuple:(module Tuple.S) ->
  ?parameters:Kernel.term list -> Definition_spec.t -> analysis
(** Compile the pattern equations into a case tree, as {!Pattern_match.compile}
    does, and find their recursive calls on right-nested tuples of the
    explicit arguments. Class dictionaries and additional fixed [parameters]
    are excluded from the tuple and cannot change in recursive calls. Nested,
    multiple and function-valued calls are translated relationally, the
    calls of a registered map's function guarded by the memberships of its
    container, which [resolve] certifies, as {!Recursive_expression.compile}
    reads them. A reference applied to fewer arguments than the function
    takes is read as its eta-expansion, whose calls are then fully applied;
    every call must be monomorphic. Nothing here depends on the
    order the calls are to decrease along, so one analysis serves every
    candidate order. *)

val analyse_match : Environment.t -> ?control:Search_control.t ->
  ?resolve:(hole:Kernel.simple_type -> Kernel.simple_type -> Datatype_registry.nesting) -> tuple:(module Tuple.S) ->
  ?parameters:Kernel.term list -> Match_spec.t -> analysis
(** {!analyse} for rich sequential patterns, compiled as
    {!Pattern_match.compile_match} does. *)

val define_with : Environment.t -> ?control:Search_control.t -> ?simp:bool -> tuple:(module Tuple.S) ->
  fact:(string -> Kernel.thm) -> analysis -> order:Kernel.term -> certificate:(Kernel.term -> Kernel.thm) -> result
(** Define by an order a package chooses, with no termination clause:
    {!prepare} at [order], prove the obligation by [certificate], given its
    statement, and {!finish}. The certificate is checked exactly as a
    user's proof would be. *)

val display : analysis -> Kernel.term list -> Kernel.term
(** [display analysis arguments]: a call of the function, its base name as
    a variable, on explicit [arguments], as a rejection quotes it. *)

val input : analysis -> Kernel.term
(** The variable standing for the tuple of explicit arguments, on which the
    order is to be well-founded. *)

val positions : analysis -> (string * Kernel.term) list
(** The explicit arguments in order, each with its name in the equations,
    or the name pattern compilation gives it, and its projection from
    {!input}. *)

val calls : analysis -> Recursive_expression.call list
(** The recursive calls, as {!obligation} quantifies them: each call's
    argument is the tuple of its explicit arguments, and its guards equate
    projections of {!input}, or fields of their constructors, with
    constructor applications. *)

val expression : analysis -> Recursive_expression.t
(** The compiled case tree of the equations over {!input}, its calls
    translated relationally. *)

val compiled : analysis -> Pattern_match.t
(** The equations' case tree, whose leaves are the completed equations;
    {!expression} is compiled from its term. *)

val parameters : analysis -> Kernel.term list
(** The fixed parameters, class dictionaries first, which no call changes. *)

val arguments : analysis -> Kernel.term list
(** Variables for the explicit arguments, in order, named apart from the
    equations; {!input} is their tuple. *)

val prepare : ?describe:(Kernel.term -> string option) -> analysis -> order:Kernel.term -> prepared
(** Fix the [order] the recursive calls must decrease along: a homogeneous
    relation on the tuples of explicit arguments, the recursive tuple its
    first argument, that mentions no free variable but the fixed
    parameters. An order that mentions others is refused naming each, with
    the sentence [describe] gives of it, if any, such as which theory
    declares a constant of its name. *)

val obligation : prepared -> Kernel.term
(** Well-foundedness and the call decreases, universally closed over fixed
    parameters, inputs, and the local binders each decrease mentions.
    Constructor equations guard only the calls in the branch taken, a
    conditional's among them. Earlier results in nested calls are treated as
    arbitrary values in later decrease obligations. *)

val finish : Environment.t -> ?control:Search_control.t -> ?simp:bool -> tuple:(module Tuple.S) ->
  fact:(string -> Kernel.thm) -> bound:World.t -> prepared -> Kernel.thm -> result
(** Check the exact termination certificate, within the grade [bound] the
    declaration requests, and construct existence, uniqueness and equations
    through the kernel. The equations rest on the termination proof, so their
    grade is its own, joined with the constructive ones of the construction,
    and lies within [bound]. Declaration and registration are atomic:
    a rejected proof, presentation or reconstruction leaves the builder intact.
    [fact] resolves the checked prelude results by their canonical names. With
    [simp] false the equations do not join the simplifier, though they are
    still its result's [simps]. *)
