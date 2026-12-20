(** Compact finite value-level doublings for a symbolic static modulus.
    No ordinary source-helper execution, execution cost, selected implementation,
    mapped operation, native execution or serialized bytes are certified. *)
type t

val create : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  Graded.Theory.t -> model:Graded.Native_natural_model.t -> width:int -> (t, Problem.t list) result
(** Retain [P(0)=1] and one closed existing [add_evaluates] witness
    [ADD(P(k),P(k),P(k+1))] for each [k < width], using the actual supplied
    model's power and addition and its declared evaluation law. The ADD
    definition is independently checked against its constructor-driven Church
    relation. Width is between 0 and 4096; traversal and proof construction share
    the request control, which every node of the retained proof terms charges
    before schema specialisation. No [2^width] successor
    numeral is expanded. *)

val validate : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  Graded.Theory.t -> t -> (unit, Problem.t list) result
(** Reconstruct and compare the retained witnesses in the current signature and
    world. A receipt is not permission to substitute a selected source body. *)

val model : t -> Graded.Native_natural_model.t
val width : t -> int
val modulus : t -> Graded.Kernel.term
(** The actual closed term [P(width)], not an expanded constructor value. *)

val initial : t -> Graded.Kernel.thm
val doublings : t -> Graded.Kernel.thm list
val evidence : t -> Graded.Kernel.thm list
(** Actual model, relation-definition, schema and derived witnesses. *)
