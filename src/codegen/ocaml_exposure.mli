(** The check that no public OCaml signature or constructor exposes a
    private datatype: a public value's type, and a public datatype's
    parameters and fields, reach only public datatypes. *)

open Graded

(** What the check reads beyond the shared lowering context: which types
    have a selected unsigned view, the layout group of a datatype, and each
    placed value with its destination, other than an instance sharing a
    generic definition. *)
type lowering = {
  context : Native_lowering.t;
  unsigned : Kernel.simple_type -> bool;
  representation : Kernel.simple_type -> Datatype_layout.group;
  values : (Kernel.term * Layout.destination) list;
}

val check : lowering -> unit
(** Refuses the first public exposure of a private datatype, blaming the
    value or datatype that exposes it. *)
