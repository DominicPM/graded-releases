(** The Rust types of a program: the representation graph of its datatypes,
    which decides the links of recursive fields and which types are [Copy],
    and the Rust type of each source type. *)

open Graded

type t

val create : Rust_program.t -> t
(** Builds the representation graph of the layout's datatypes and the graph
    of the source datatypes, refusing a native tuple or option alias in a
    recursive representation cycle. *)

val graph : t -> Type_graph.t

val dependencies : t -> Kernel.simple_type -> Kernel.simple_type list
(** The types a type's representation holds directly. A callable has its own
    reference-counted indirection, a native deque or vector owns its
    elements behind its allocation, and an external quotient, natural or
    codata type is an unknown leaf. *)

val boxed : t -> Kernel.simple_type -> Kernel.simple_type -> bool
(** [boxed types parent field]: whether the field of the parent datatype
    holds its value through a link, since it lies in the parent's recursive
    representation cycle, or since it is a datatype that makes a variant of
    a recursive parent more than Clippy's 200 bytes larger than the next. *)

val copy : t -> Kernel.simple_type -> bool
(** Whether values of the type are [Copy]: other than a natural, an
    unsigned view, or a type whose every reachable field in the source
    datatypes is another source datatype, with no cycle reachable. *)

val ty : Rust_program.t -> Kernel.simple_type -> Rust_ir.ty
(** The Rust type of a source type, from the declaration being lowered. A
    natively presented datatype is written as the native type itself. *)

val boundary_type : Rust_program.t -> Kernel.simple_type -> Rust_ir.ty
(** The type of a value crossing a mapped representation's boundary: its
    external target, or else its Rust type. *)

val clone_kind : Rust_program.t -> Kernel.simple_type -> string option
(** The kind of a datatype's layout that its values are cloned as: an
    [array], [list], [record], [tuple], [option] or other [datatype], or
    none for a native Boolean or a type with no layout. *)

val carries_array : Rust_program.t -> Kernel.simple_type list -> Kernel.simple_type -> bool
(** [carries_array program seen source]: whether a value of the type may
    hold a native array, through its type arguments or the fields of its
    source datatype, not looking again inside the types [seen]. *)

val mapped_boundary : Rust_program.t -> Kernel.simple_type -> bool
(** Whether the type mentions one crossing a mapped representation's
    boundary. A returned callable carries its own value representation, so
    none of its types may cross an unimplemented boundary; a codec-free
    carrier is its own representation, which nothing converts across. *)
