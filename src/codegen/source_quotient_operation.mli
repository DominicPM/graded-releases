(** Checked equations for an operation on quotient representatives.

    Such an equation is source correspondence only. It does not select an
    executable quotient representation, admit recursion or prove that a
    native operation, compiler, or serialized bytes implement it. *)

type t
type input = Projected of Graded.Kernel.term | Direct of Graded.Kernel.term
(** A source input is either the projection of a quotient representative or
    a direct variable of its own type. *)

val create : ?world:Graded.World.t -> Graded.Theory.t -> quotient:Source_quotient.t ->
  operation:Graded.Kernel.term -> law:Graded.Kernel.thm -> (t, Problem.t list) result
(** Admit a closed theorem [∀x₁ … xₙ. f a₁ … aₙ = b], where each
    [aᵢ] is either the actual quotient projection [q xᵢ] or the direct
    variable [xᵢ]. The quantified variables occur exactly once, in any
    quantifier order; input order follows the operation application. With
    no inputs the theorem is the unquantified [f = b], as for a constant
    such as a quotient's zero.
    [f] is the exact fully instantiated source constant applied to its closed
    fixed prefix. The result [b] may be a projection [q r] or a direct value
    of another type, such as a Boolean comparison. The theorem is admitted in
    the selected signature/world; the result expression is retained exactly
    and no representative choice is performed. *)

val projection : ?world:Graded.World.t -> Graded.Theory.t -> quotient:Source_quotient.t ->
  (t, Problem.t list) result
(** Admit the quotient's own projection [q] as an operation by its
    reflexive law [∀p. q p = q p]: its input is the representative itself. *)

val is_projection : t -> bool
(** Whether the operation is its quotient's projection, whose representative
    is its single direct input and needs no helper. *)

val validate : ?world:Graded.World.t -> Graded.Theory.t -> t -> (unit, Problem.t list) result
(** Revalidate the original quotient, exact operation, and source theorem in
    the selected signature and world. *)

val operation : t -> Graded.Kernel.term
val quotient : t -> Source_quotient.t
val law : t -> Graded.Kernel.thm
val inputs : t -> Graded.Kernel.term list
val arguments : t -> input list
val argument_types : t -> Graded.Kernel.simple_type list
(** The actual source input types, accounting for each projection. *)

val result_type : t -> Graded.Kernel.simple_type
(** The source result type of the checked operation. *)

val projected_result : t -> bool
(** Whether the law's result is the selected quotient projection. *)

val representative : t -> Graded.Kernel.term
(** The exact projected representative, or the direct result expression,
    in the specialised law. *)

val helper : t -> Graded.Kernel.term option
(** The exact closed helper prefix when the representative is a saturated
    call on the original representative variables in the same order. This
    recognition does not itself admit the helper's execution. A projection
    ({!is_projection}) has none: its representative is its input. *)
