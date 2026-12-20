(** The OCaml forms of the program's constructors: how each source
    constructor is written, by the layout presenting its datatype, and the
    declaration whose visibility a use of it is checked against. *)

open Graded

type t

val create : Ocaml_program.t -> t
(** Checks each layout's record fields and places its variant
    constructors, refusing a [None] or [Some] constructor that would shadow
    the native option, a constructor of more than 1024 fields, or a native
    array that does not wrap the native list. *)

val table : t -> (Ocaml_ir.constructor_template * int) Ocaml_ir.Terms.t
(** Each source constructor's template and number of fields. *)

val location : t -> Kernel.term -> Layout.destination option
(** The declaration a constructor belongs to: its own for a variant, and
    otherwise its datatype's. *)
