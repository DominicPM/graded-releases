(** Checked array source operations for functional lowering.

    An array operation is bound only by a checked law of a selected array
    presentation ({!Graded.Native_array_package}), whose definition fixes the
    operation by its action on the wrapped list: indexing, length, update,
    push, make and fold. Each call is the law's operation at the actual
    instance of its polymorphic type. Native representations, speed and
    failure behaviour remain backend obligations. *)

type kind = Graded.Native_array_package.role

type t
type catalogue

val kind : t -> kind
val source : t -> Graded.Kernel.term
(** The operation at the instance of the call. *)

val array : t -> Graded.Kernel.simple_type
(** The array type the operation acts on at that instance. *)

val arity : t -> int
(** Two for indexing, push and make; one for the length; three for update
    and fold. *)

val evidence : t -> Graded.Kernel.thm list
(** The law, the law constant's definition and the presentation's exhaustion
    theorem. *)

val none : catalogue
(** No bound operation. *)

val bound : catalogue -> bool
(** Whether any operation is bound. *)

val laws : catalogue -> Graded.Kernel.thm list
(** The evidence of every bound operation, in binding order. *)

val create : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  Graded.Theory.t -> Mapping.t -> (catalogue, Problem.t list) result
(** Bind every law of every array presentation selected in the mappings,
    revalidated in the theory's signature and world. The index law's absent
    and present values must be the constructors of the option presentation
    selected for its result. An open, foreign or excessive-world law, or an
    operation two presentations bind, is refused with [export.array.law]. *)

val validate : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  Graded.Theory.t -> Mapping.t -> catalogue -> (unit, Problem.t list) result
(** Reconstruct the catalogue in the current signature and world and require
    the same operations and evidence. *)

val match_call : ?control:Graded.Search_control.t -> ?allow_partial:bool -> catalogue -> Graded.Kernel.term ->
  (t * Graded.Kernel.term list) option
(** Inspect one maximal application spine: a bound operation at an instance
    of its type, applied to all of its operands, or with [allow_partial] to
    a prefix of them, the function of the remaining ones, whose operand list
    is then shorter than its {!arity}. Every other head, and a partial
    application without [allow_partial], gives [None] and remains an
    ordinary call. *)
