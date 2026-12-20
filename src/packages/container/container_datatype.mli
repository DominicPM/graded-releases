(** Checked container presentations for finite datatype layers. *)
type prepared = private {
  datatype : Datatype.t;
  parameter : Kernel.simple_type;
  slots : Kernel.term list list;
  presentation : Container.presentation;
  obligations : Container.prepared;
  equations : Kernel.thm list;
  position_rules : Kernel.thm list;
  admissibility : Kernel.thm;
}
val separating : prepared -> Kernel.thm
(** Equal shapes and content graphs determine equal layer values. *)

val related : prepared -> Kernel.term -> Kernel.term -> Kernel.term -> Kernel.term
(** Matching constructors, equal fixed fields and related recursive fields. *)

val relation_preserves : prepared -> Kernel.thm
(** The constructor-wise relation preserves shapes and relates all matching
    content positions, suitable for a source-facing coinduction principle. *)

val coinduction : prepared -> observer:Kernel.term -> Kernel.thm -> Kernel.thm
(** Restate a checked representation-level principle using matching layer
    constructors, without exposing the representation's shapes and positions. *)

module Make (_ : Datatype.Package) (_ : Unit_representation.S) : sig
  val prepare : Environment.t -> name:Ident.t -> parameter:Kernel.simple_type -> Datatype.t -> prepared
  val certify : Kernel.signature -> prepared -> Container.t
end
