(** Loops and early returns: the control flow of a function body that
    Sail's rewrites leave as calls of their own.

    A [foreach] loop runs its body over the indices of an interval of
    naturals or of [range_by start stop step]: a pure loop is a [foldl] of
    its body over them, and a computation [for_each] of them. A [while] or
    [until] loop with a termination measure is [while_loop] or
    [until_loop] of the carried variables. A pure body that returns early
    is a value of a sum that its function boundary makes its result, and a
    computation that returns early is a body whose abrupt endings are its
    returns or exceptions. The expressions within these constructs are
    translated by the translation of terms ({!Terms}), which supplies its
    own translation of them. *)

open Libsail

(** The translation of the expressions within a loop or a body: a number
    with its kind, a pure value and a computation, in a context; and
    whether an expression has an effect. *)
type translation = {
  numeric : Context.context -> Type_check.tannot Ast.exp -> Graded.term * Context.kind;
  value : Context.context -> Type_check.tannot Ast.exp -> Graded.term;
  computation : Context.context -> Type_check.tannot Ast.exp -> Graded.term;
  effectful : Type_check.tannot Ast.exp -> bool;
}

(** Start translating a definition. *)
val begin_definition : unit -> unit

(** Whether the definition translated since {!begin_definition} sequences
    sums, in a pure body that returns early, and so needs the sequencing
    notation of sums. *)
val sequences : unit -> bool

(** A [foreach] loop, as the rewrites leave it: the arguments [start],
    [stop], [step], the direction, the carried variables and the body of
    [foreach#]. With [~monadic], the loop is a computation. *)
val foreach : translation -> Context.context -> monadic:bool -> Type_check.tannot Ast.exp list -> Graded.term

(** A [while] loop, or with [~until] an [until] loop, with its termination
    measure, as the rewrites leave it: the condition, the carried
    variables, the body and the measure of [while#t] or [until#t]. *)
val measured : translation -> Context.context -> until:bool -> Type_check.tannot Ast.exp list -> Graded.term

(** Emit a loop whose condition and body can be observed over arbitrarily
    many iterations. Its arguments are the condition, locals and body. *)
val unbounded : translation -> Context.context -> until:bool -> Type_check.tannot Ast.exp list -> Graded.term

(** Lift well-founded blocks in a body containing unbounded loops or
    calls that can diverge. Resolve partial-call markers before printing. *)
val partial_body : Graded.term -> Graded.term

(** A pure body that returns early, as the function boundary of a value of a
    sum: [Inl x] once the body has returned [x], and [Inr y] when it goes on
    with [y]. *)
val early_body : translation -> Context.context -> Type_check.tannot Ast.exp -> Graded.term

(** A computation that returns early, as the function boundary of a body
    whose abrupt endings are returns or exceptions: each part that does not
    return is lifted into the body with its exceptions, and each return is
    an abrupt ending of the body. *)
val escaping_body : translation -> Context.context -> Type_check.tannot Ast.exp -> Graded.term
