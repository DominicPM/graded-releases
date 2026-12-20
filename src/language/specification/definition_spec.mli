(** Typed presentations of equations. No parsing or declaration occurs here. *)
type variable = string * Kernel.simple_type

type pattern =
  | Variable of variable
  | Constructor of Kernel.term * pattern list
(** A constructor pattern applies a declared constructor constant to one
    pattern for each of its fields, so patterns nest. A tuple [(a, b)] is the
    pattern of the product's constructor. *)

type clause = {
  quantified : variable list;
  arguments : pattern list;
  body : Kernel.term;
}

type t = {
  name : Ident.t;
  signature : Kernel.simple_type;
  clauses : clause list;
  context : Ident.t list;
}
(** Recursive references are variables with the canonical [name] and
    [signature]. Equations share that signature; pattern variables bind the
    body. [quantified] selects the initial order of universal quantification;
    remaining argument variables are quantified in pattern order.

    [context] names the classes whose dictionaries lead [signature]. They are
    ordinary arguments to the definition and to the kernel; what the classes
    add is that a later use supplies them from the type rather than writing
    them, exactly as it does for a method. An empty context therefore means
    every argument is the caller's to write, including one that happens to
    be a dictionary. *)

val pattern_term : pattern -> Kernel.term

val pattern_variables : pattern -> variable list
(** The variables of a pattern, from left to right. *)

val equations : t -> Kernel.term
(** Render the presentation as a conjunction of universally quantified equations. *)

val of_equations : Kernel.term -> t
(** Decompose typed equations into nested patterns, rejecting mixed heads
    and patterns that apply anything but a constant.
    The context is empty: equations record what the leading arguments are,
    never which of them a later use is expected to supply for itself.
    Intended for syntax front ends. The definition package validates the full
    presentation, including values assembled directly as OCaml records. A
    refusal raises {!Refusal.Refused}. *)
