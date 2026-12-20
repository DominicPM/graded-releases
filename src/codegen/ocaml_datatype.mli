(** The OCaml declarations of a program's datatypes and codata types, in
    groups of mutually recursive declarations in dependency order: a variant,
    record or native alias for each datatype group, and for each codata type
    an abbreviation of its layer under [Lazy.t] with the layer's record. *)

open Graded

(** What the declarations read from the lowering of the program, beyond its
    shared context: which groups the runtime support keeps, the naming of
    type variables in a fresh scope, the OCaml type of a source type, and the
    qualified name of a destination. *)
type lowering = {
  context : Native_lowering.t;
  runtime_group : Datatype_layout.group -> bool;
  variable_scope : unit -> unit;
  variable : string -> string;
  ty : Kernel.simple_type -> Ocaml_ir.ty;
  qualified : Layout.destination -> string;
}

val declarations : lowering -> Ocaml_ir.datatype list list
(** The groups the program keeps, each a strongly connected component of
    the representation graph. A native tuple or option alias in a recursive
    cycle is refused, since it has no OCaml serialisation. *)
