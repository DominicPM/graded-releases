(** Checked source declarations grouped into requested native representations.
    This validates layout metadata, not native semantics or proof authority. *)
type group = private {
  ty : Graded.Kernel.simple_type;
  binding : Functional_native.datatype_binding;
  constructors : (Functional_ir.constructor * string * Doc_ir.t option) list;
  instances : Functional_ir.datatype list;
}
type t
val build : ?control:Graded.Search_control.t -> Functional_native.input -> (t, Problem.t list) result
(** Cover every actual instance exactly once. A scheme must be the original
    admitted declaration. Shared instances must agree on placement, constructor
    names and documentation. Mixing generic and instance representations of
    one declaration is refused. Native identifier/visibility policies remain
    the backend's responsibility. *)

val groups : t -> group list
val find : t -> Graded.Kernel.simple_type -> group option
(** Look up an actual instance, or a schematic field type by nominal declaration
    identity. Schematic lookup is available only for generic representations. *)
