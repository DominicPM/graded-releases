(** The source eliminator applications the OCaml lowering reads as case
    analyses instead of calls. *)

open Graded

type t

val create : Native_lowering.t -> Ocaml_constructors.t -> t
(** The eliminators of the declared datatypes, with the program's
    constructor forms. *)

val eliminator : t -> Kernel.term -> Graded.Datatype.t option
(** The datatype whose eliminator a constant is. *)

val eliminated : t -> Functional_ir.expression -> Functional_ir.expression list ->
  (Functional_ir.expression list * Functional_ir.expression * Functional_ir.constructor list option) option
(** The handlers and scrutinee of an unmapped saturated application of a
    datatype's eliminator to one handler for each constructor, in declared
    order, then the scrutinee: with the scrutinee's constructors when each
    is natively matched, and none for a presented natural, which is tested
    instead. *)
