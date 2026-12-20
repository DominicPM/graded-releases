(** The source calls the Rust lowering reads as native operations on a
    datatype instead of calls: a record field's checked selector, read as
    the field, and an eliminator applied to its handlers and scrutinee, read
    as a case analysis that evaluates only the branch taken. *)

open Graded

type t

val create : Native_lowering.t -> Rust_constructors.form Rust_ir.Terms.t -> t
(** The selectors of the layout's records and the eliminators of the
    declared datatypes, with the program's constructor forms. *)

val selector_index : t -> Kernel.term -> int option
(** The position of the record field a constant selects. *)

val eliminator : t -> Kernel.term -> Graded.Datatype.t option
(** The datatype whose eliminator a constant is. *)

val eliminated : t -> Kernel.term -> Functional_ir.expression list ->
  (Functional_ir.expression * (Kernel.term * Functional_ir.binding list * Functional_ir.expression) list) option
(** The scrutinee and branches of a saturated application of an eliminator
    to one abstraction over each constructor's fields, in declared order,
    then the scrutinee, of a datatype whose every constructor is natively
    matched: each branch's constructor, field bindings and body. *)

val natural_eliminated : t -> Kernel.term -> Functional_ir.expression list ->
  (Functional_ir.expression * Functional_ir.expression * Functional_ir.binding * Functional_ir.expression) option
(** The natural, zero value, predecessor binding and successor body of an
    application of the naturals' eliminator to its zero value, an
    abstraction over the predecessor and a presented natural. *)

val analysed : t -> Functional_ir.expression -> Functional_ir.expression option
(** The scrutinee of an unmapped application lowered as a case analysis. *)

(** {1 Shared calls}

    The calls a case's scrutinee makes and one of its branches makes again
    are each computed once, into a local, before the case. *)

val same : Functional_ir.expression -> Functional_ir.expression -> bool
(** Whether two applications of locals and globals are the same. *)

val shareable : t -> Functional_ir.expression -> bool
(** Whether an expression is a first-order call of a global, applied only
    to locals, globals and such calls, that is neither a constructor nor a
    record selector. *)

val occurs : Functional_ir.expression -> Functional_ir.expression -> bool
(** [occurs part value]: whether [part] is the same as [value] or one of
    its subexpressions. *)
