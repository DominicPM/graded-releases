(** Target-role and arity of a checked natural source operation. *)
val describe : Natural_operation.kind -> Natural_model.role * int * string option
(** The optional string is the validated decimal digits of a literal. This
    mapping does not select a provider or authorize any target operation. *)

val fits : bound:string -> string -> bool
(** Whether decimal digits denote a natural no larger than the decimal
    [bound], the largest value of a backend's native integer literals. *)

val literal : Functional_ir.expression -> string option
(** The decimal digits of a natural literal, or of a successor applied,
    possibly repeatedly, to one. [None] for any other expression. *)

val successor_literal : Natural_operation.kind -> Functional_ir.expression list -> string option
(** The decimal digits of a successor applied, possibly repeatedly, to a
    literal, as in [Suc (Suc 0)]. A target whose literal and successor are
    both exact gives that natural for either form, so the chain may be
    written as the one literal it denotes. [None] for any other operation. *)

val branches : Functional_ir.matching -> (Functional_ir.branch * Functional_ir.branch) option
(** The [Zero] and [Suc] branches of a match on a natural, in that order,
    when it has exactly those two. *)

val naturals : Graded.Datatype.t -> bool
(** Whether a declared datatype is the naturals, its constructors [Zero]
    and then [Suc]. Its eliminator, applied as [nat.case z s n], takes the
    zero value [z] and then the successor handler [s]: like a match on [n],
    it is a test of [n] against zero, which a target compiles so that only
    the branch taken is evaluated. *)
