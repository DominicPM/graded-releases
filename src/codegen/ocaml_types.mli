(** The OCaml types of a program: the type variables of the item being
    lowered, the OCaml type of each source type and of each value crossing
    a mapped representation's boundary, and the visibility of the
    declarations a type names. *)

open Graded

type t

val create : Ocaml_program.t -> Ocaml_views.t -> natural:Natural_model.t option -> t
(** The types of a program whose naturals the given model presents. *)

val variable_scope : t -> unit
(** Starts naming the type variables of a new item. *)

val variable : t -> string -> string
(** The OCaml name of a source type variable in the current item: ['a] to
    ['z], then ['a26] onwards, by first use. *)

val representation : t -> Kernel.simple_type -> Datatype_layout.group
(** The layout group presenting a datatype, refusing a type with none. *)

val access : t -> Layout.destination -> Layout.destination -> unit
(** [access types caller target] refuses a reference from [caller] to a
    private [target] in another compilation unit. *)

val check_types : t -> Layout.destination -> Kernel.simple_type list -> unit
(** Checks that a declaration may name the datatypes the types reach. *)

val ty : t -> Kernel.simple_type -> Ocaml_ir.ty
(** The OCaml type of a source type. *)

val native_constructor : t -> Ocaml_ir.constructor_template -> Ocaml_ir.constructor_form
(** The constructor a template writes, refusing a native array's, which is
    converted from its list instead. *)

val boundary_type : t -> Kernel.simple_type -> Ocaml_ir.ty
(** The type of a value crossing a mapped representation's boundary: its
    external target, or else its OCaml type. *)

val converts : t -> Kernel.simple_type -> bool
(** Whether a type's representation has codecs. *)

val encode : t -> Kernel.simple_type -> Ocaml_ir.expression -> Ocaml_ir.expression
(** A value converted to its type's external representation. A codec-free
    carrier is its own representation, which nothing converts. *)

val decode : t -> Kernel.simple_type -> Ocaml_ir.expression -> Ocaml_ir.expression
(** A value converted from its type's external representation. *)

val converted : Native_lowering.t -> Kernel.simple_type ->
  (Kernel.simple_type * Mapping.representation) option
(** The first carrier with codecs a type is or holds, with its
    representation. Such a carrier is converted where a boundary sees it
    whole; one inside a composite or callable component would cross
    unconverted. *)

val natural : t -> Natural_model.t option
(** The natural model presenting the program's naturals. *)
