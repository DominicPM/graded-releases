(** Proof-producing recovery of source presentations. This module does not
    register equations, unfold representation functions or grant execution
    authority. Functional lowering must still prove source correspondence. *)

type t
type receipt
type evidence = private {
  fact : Graded.Ident.t;
  retained_theory : Graded.Theory_name.t;
  origin : Graded.Source.range option;
  theorem : Graded.Kernel.thm;
}
type instance_evidence = private {
  instance : Graded.Theory.instance_reduction;
  operation : Graded.Kernel.term;
  theorem : Graded.Kernel.thm;
  retained_theory : Graded.Theory_name.t;
}

val create : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  contexts:Graded.Theory.t list -> Graded.Theory.t -> t
(** Index only closed, world-admissible equations from the supplied immutable
    contexts which the current signature admits. No ambient simplifier or
    hidden support context is consulted. Within one request control the
    catalogue for the same theory, contexts and world is built once; a repeat
    returns it for one step, and another control indexes afresh. *)

val default_projection : t -> Graded.Kernel.term ->
  (receipt option, Problem.t list) result
(** Recover a unary field projection only when checked equations cover every
    actual typed constructor exactly once. Constructor arguments must be
    distinct quantified variables, with no additional quantifiers, and each
    result must be one of those fields. [None] leaves ordinary source selection
    unchanged. Callers must try explicit equation bundles first. *)

val constructor_projections : t -> Graded.Kernel.term ->
  ((Graded.Kernel.term * receipt) list option, Problem.t list) result
(** For the actual typed sole constructor of a single-constructor datatype
    instance, return one [(selector, receipt)] per constructor slot, in slot
    order. Each selector is instantiated at the actual instance type, so
    [selector : instance -> field_i]; each receipt is exactly what
    [default_projection selector] returns and revalidates through [validate].
    Candidate selectors come only from the closed, world-admissible equations
    indexed by [create] whose sole argument is headed by this constructor.
    [None] when the datatype has several constructors or none with fields,
    when a slot has no unary selector with complete checked projection
    equations, or when two selectors cover one slot. Selector names are
    presentation only: recovery grants neither record layout nor execution
    authority, and consumers still prove source correspondence. *)

val projection_slot : receipt -> int option
(** The zero-based constructor slot a single-constructor projection receipt
    selects, read from its checked equation. [None] for every other receipt. *)

val rewrite_entry : t -> ?implementation:(string * Equation_bundle.origin) ->
  Equation_bundle.entry -> (receipt option, Problem.t list) result
(** Rewrite only right-hand sides using the canonical computation equations of
    actual declared instances. Source heads and patterns remain unchanged. The
    original selected entry and any explicit bundle provenance are retained;
    no implementation-body definition or ambient simplifier rule is used. *)

val dispatch_conversion : t -> Graded.Kernel.term ->
  (Graded.Kernel.thm option, Problem.t list) result
(** The closed theorem [term = rewritten] that rewrites every applied instance
    operation by the canonical computation equation of its actual declared
    instance, as {!rewrite_entry} does for right-hand sides. [None] when no
    instance computation applies. The term must be admitted in the current
    signature and world; no definition or ambient simplifier rule is used. *)

val eta_expand_alias : t -> Equation_bundle.entry -> (receipt option, Problem.t list) result
(** Turn a default named alias [f = rhs] of the same first-order function type
    into checked saturated equations [f args = rhs args]. The right side is a
    closed application tree of actual admitted constants, each node of which
    charges the request control. Callable arguments in the exported signature,
    variable heads and abstractions are not rewritten; no helper body is
    evaluated and no callable or recursive execution authority is granted.
    Callers must preserve explicit equation choices instead of applying this
    default transformation to them. *)

val eta_expand_after_dispatch : t -> receipt -> (receipt option, Problem.t list) result
(** Compose named-alias eta expansion onto a revalidated default dispatch
    receipt, retaining its one original selection and all canonical evidence.
    Explicit bundle selections and other receipt kinds are not transformed. *)

val entry : receipt -> Equation_bundle.entry
val original : receipt -> Equation_bundle.entry option
val evidence : receipt -> evidence list
val instance_evidence : receipt -> instance_evidence list
val json : receipt -> Graded_wire.Json.t
val label : receipt -> string
val validate : t -> constant:Graded.Kernel.term -> receipt ->
  (unit, Problem.t list) result
(** Recheck actual source identity, signature, world and availability of the
    original evidence before consuming a retained receipt. *)

val validate_selection : t -> constant:Graded.Kernel.term ->
  equations:Graded.Kernel.thm list -> implementation:(string * Equation_bundle.origin) option ->
  receipt -> (unit, Problem.t list) result
(** Additionally bind a receipt to the exact derived source equations and
    original explicit implementation choice selected by its consumer. *)
