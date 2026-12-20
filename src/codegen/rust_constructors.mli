(** The Rust form of each source constructor of a program's datatypes, and
    the path by which an expression or pattern names it: a variant, a
    record, tuple or tuple struct, a Boolean literal, [Some] or [None], a
    deque's cons or empty case, or a native array's wrapping of its list. *)

open Graded

(** A constructor's datatype's destination, its form, the instance type it
    builds, and the declared fields, which decide its links. *)
type form = Layout.destination * Rust_ir.constructor_form * Kernel.simple_type * Kernel.simple_type list

type t

val create : Rust_program.t -> t
(** The form of each constructor of each layout group's instances, refusing
    an invalid record field or variant name, a constructor of more than
    1024 fields, and a native array not wrapping a native list. *)

val table : t -> form Rust_ir.Terms.t
(** The forms, by constructor. *)

val record_phantoms : t -> Rust_ir.datatype list -> unit
(** Records the [PhantomData] marker field of each declared struct, which
    constructions fill and patterns ignore. *)

val path : t -> Layout.destination -> Rust_ir.constructor_form -> Rust_ir.constructor_ref
(** The constructor as named from the declaration being lowered, refusing
    one with a private record field outside the record's module. *)
