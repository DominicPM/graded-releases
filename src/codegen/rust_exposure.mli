(** The check that no Rust item exposes a datatype less visible than
    itself: a crate-visible or public value's type, and a visible datatype's
    parameters and fields, reach only datatypes at least as visible. A
    private datatype at the crate root covers a crate-visible signature,
    since every descendant module can name it. *)

open Graded

(** What the check reads beyond the shared lowering context: which types
    have a selected unsigned view, the layout group of a datatype, and each
    placed value with its destination. *)
type lowering = {
  context : Native_lowering.t;
  unsigned : Kernel.simple_type -> bool;
  representation : Kernel.simple_type -> Datatype_layout.group;
  values : (Kernel.term * Layout.destination) list;
}

val check : lowering -> unit
(** Refuses the first exposure of a datatype beyond its requested
    visibility, blaming the value or datatype that exposes it. *)
