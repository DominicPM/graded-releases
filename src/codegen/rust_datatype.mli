(** The Rust declarations of a program's datatypes and codata types: an
    enum, struct, tuple struct or native alias for each datatype group the
    program keeps, with the traits it derives and the links its recursive
    fields hold, then a shared lazy cell and its layer struct for each codata
    type. *)

open Graded

(** What the declarations read from the lowering of the program, beyond its
    shared context: which types have a selected unsigned view, which groups
    the runtime support keeps, the representation graph and whether a field
    of a type is held through a link, the allocation of type parameter names
    in a fresh scope, the declaration being entered, the Rust type of a
    source type, and the path of a destination from there. *)
type lowering = {
  context : Native_lowering.t;
  unsigned : Kernel.simple_type -> bool;
  runtime_group : Datatype_layout.group -> bool;
  graph : Type_graph.t;
  boxed : Kernel.simple_type -> Kernel.simple_type -> bool;  (** [boxed parent field]. *)
  parameter_scope : unit -> unit;
  parameter : string -> string;
  enter : Layout.destination -> unit;
  ty : Kernel.simple_type -> Rust_ir.ty;
  qualified : Layout.destination -> string;
}

val tuple : Functional_native.datatype_binding -> bool
(** Whether a datatype with no selected representation is a tuple struct:
    its sole constructor has the datatype's own name. *)

val declarations : lowering -> Rust_ir.datatype list
(** The declarations, in the order of the layout's groups and then of the
    codata types. A datatype derives [Debug] when no field, directly or
    through another datatype, is a callable, an opaque quotient or codata;
    it is ordered when {!Order_admission} admits it, and linked when a
    recursive field holds its values, unless it is a native tuple or option.
    A struct with a type parameter that no field uses gets a [PhantomData]
    marker field. Equality admission is decided later, from the program. *)
