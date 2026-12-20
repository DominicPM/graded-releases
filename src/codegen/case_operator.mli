(** Checked canonical case operators from the actual selected equations.
    These receipts record source contractions and the selected constructor
    shape. They do not certify recursive calls, target execution or bytes. *)
type branch = private {
  constructor : Graded.Kernel.term;
  fields : Graded.Kernel.simple_type list;
  contraction : Graded.Kernel.thm;
}
type t

val certify : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?context:Graded.Theory.t -> ?syntax:Graded.Syntax_context.t ->
  Graded.Theory.t -> input:Graded.Kernel.simple_type ->
  result:Graded.Kernel.simple_type -> Equation_bundle.entry ->
  (t, Problem.t list) result
(** Require the complete registered constructor interface and exactly one
    selected equation per constructor. Handlers and fields are distinct
    variables; each right side is precisely that constructor's handler applied
    to its fields. Extra overlaps, fallbacks, self rules and helper reductions
    are refused. Each universal contraction is its constructor's selected
    rule itself, quantified over its handlers and then its fields, and must
    state exactly the expected contraction. Registry equations and ambient
    simplifier rules are never substituted for the selection. All evidence is
    closed, nominally admitted and within the current world; type schemes are
    freshened before matching. Constructor exhaustion is independently
    checked by [Source_constructor_coverage]. *)

val validate : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?context:Graded.Theory.t -> ?syntax:Graded.Syntax_context.t ->
  Graded.Theory.t -> Equation_bundle.entry -> t -> (unit, Problem.t list) result
(** Recheck the exact selection and current interface before consumption. *)

val operator : t -> Graded.Kernel.term
val equations : t -> Graded.Kernel.thm list
val branches : t -> branch list
val exhaustion : t -> Graded.Kernel.thm
val datatype_evidence : t -> Graded.Kernel.thm list
(** Closed, instantiated exhaustion, injectivity and stated constructor
    distinction facts admitted while reconstructing this exact case
    interface. *)

val distinctness : t -> Graded.Constructor_distinctness.t option
(** The basis of the case datatype's distinctness when it is derived from
    an index, whose premises were admitted in place of its rules: a proof
    decides an equation of two constructions by its procedure. *)
