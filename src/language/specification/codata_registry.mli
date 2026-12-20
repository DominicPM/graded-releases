(** Immutable checked observation metadata, distinct from inductive constructors. *)
type mapping = { constant : Kernel.term; computation : Kernel.thm; equations : Kernel.thm list; reductions : Kernel.thm list;
  admissibility : Kernel.thm; separating : Kernel.thm;
  composition : Kernel.thm;
      (** Checked map composition at independent source, intermediate and target types. *)
  components : mapping list; constructors : Kernel.term list }
type observation = private { name : Ident.t; constant : Kernel.term; result : Codata_spec.result; mapping : mapping option }
type t = private {
  ty : Kernel.simple_type;
  observations : observation list;
  coinduct : Kernel.thm;
  representation_coinduct : Kernel.thm;
      (** The shape/content principle used by package proof reconstruction. *)
  inhabited : Kernel.thm;
  unfold : Kernel.term;
  unfold_simps : Kernel.thm list;
  state_ty : Kernel.simple_type;
  layer_ty : Kernel.simple_type;
}
val observation : mapping:mapping option -> name:Ident.t -> constant:Kernel.term -> result:Codata_spec.result -> observation
(** An observation and, exactly when its result is nested, the mapping of
    the layer it observes; otherwise [Invalid_argument]. *)

val make : ty:Kernel.simple_type -> observations:observation list -> coinduct:Kernel.thm -> representation_coinduct:Kernel.thm ->
  inhabited:Kernel.thm -> unfold:Kernel.term -> unfold_simps:Kernel.thm list ->
  state_ty:Kernel.simple_type -> layer_ty:Kernel.simple_type -> t
type state
val empty : state
val entries : state -> (Ident.t * t) list
val find : state -> Ident.t -> t
val register : state -> Ident.t -> t -> state
val merge : state list -> state
(** Coalesce identical complete metadata; reject conflicting entries with the
    same registered name, even when they retain the same corecursor. *)
