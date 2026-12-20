(** The unsigned views an OCaml lowering selects, with their storage, and
    those its types use. *)

open Graded

type t

val create : Native_lowering.t -> t
(** The selected views, refusing one whose storage OCaml cannot provide. *)

val selected : t -> Kernel.simple_type -> bool
(** Whether a view is selected for a type, without using it. *)

val unsigned : t -> Kernel.simple_type -> Ocaml_ir.unsigned_binding option
(** The view selected for a type, recording its use. *)

val unsigned_in : t -> Kernel.simple_type -> Ocaml_ir.unsigned_binding option
(** The first view a type or one of its arguments uses. *)

val expression_unsigned : t -> Functional_ir.expression -> Ocaml_ir.unsigned_binding option
(** The first view the type of an expression or of one of its
    subexpressions uses. *)

val refusal : Ocaml_ir.unsigned_binding -> string -> 'a
(** Refuses a view, at its selection or else its declaration. *)

val used : t -> instance:(Kernel.simple_type -> bool) -> Ocaml_ir.unsigned_binding list
(** The views used, in selection order, refusing a selected view of a type
    that is neither used nor an [instance] of the mappings. *)
