(** How an OCaml program represents and owns its native arrays. Arrays are
    updated in place when the program uses every value holding one once
    and each root can copy those it takes from its caller, who keeps them;
    never when the target keeps every array persistent. Otherwise, the
    arrays of the classes the ownership analysis finds owned are updated in
    place while a root's call owns them: such a site builds an owned array,
    and such an update takes the call's own copy of an array it does not
    own. Each root taking arguments then computes its body as one call. *)

open Graded

type t

val native_array : Native_lowering.t -> Kernel.simple_type -> bool
(** Whether a type is presented as a native array. *)

val create : Native_lowering.t -> Ocaml_eliminations.t -> persistent:bool -> natural:Natural_model.t option ->
  runtime_order:Functional_program.definition list -> t
(** Analyses the ownership of the program's arrays, unless it has none or
    the target keeps them [persistent]. *)

val native : t -> bool
(** Whether the program presents any type as a native array. *)

val ownership : t -> Functional_ownership.t option
(** The ownership analysis, when one ran. *)

val copies : t -> Functional_ownership.copy list
(** The copies of arrays the analysis requires. *)

val in_place : t -> bool
(** Whether every array is updated in place. *)

val owning : t -> bool
(** Whether a root's call owns the arrays of the owned classes. *)

val representation : t -> Ocaml_array.representation
(** The runtime representation of arrays: linear in place, otherwise
    persistent. *)

val path : t -> string -> string list
(** The path of an operation of the arrays' runtime module. *)

val slot : t -> string list option
(** The natural model's slot, with which reads and updates test the slot
    against the length, and a read matched at once builds no option. *)

val owns : t -> Functional_ir.expression -> bool
(** Whether a site builds an array its root's call owns. *)

val claims : t -> Functional_ir.expression -> bool
(** Whether an update takes its root's call's own copy of the array. *)

val reads : t -> (string list * string list * string list * string list) option
(** With the slot, the runtime's [get], [within], [entry] and [entry_or]. *)

val renewed : t -> Kernel.term -> bool
(** Whether each use of a constant builds its own arrays, in place. *)
