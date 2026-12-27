(** Seeded random well-typed terms over the initial signature, and a de Bruijn
    reference for alpha-equivalence and substitution that is independent of the
    kernel's named-variable algorithms.  Names are drawn from a small pool at
    several types, so binders clash with each other and with free variables. *)

open Graded
open Kernel

(** {1 Generation} *)

(** The type variable [α]. *)
val alpha : simple_type

(** The function type from the first type to the second. *)
val fun_ty : simple_type -> simple_type -> simple_type

(** The pool of variable names. *)
val names : string list

(** The argument types of generated applications and binders. *)
val argument_types : simple_type list

(** The constants generated terms may use. *)
val constants : term list

(** An element of a non-empty list, chosen by the state. *)
val pick : Random.State.t -> 'a list -> 'a

(** The domain and codomain of a function type. *)
val domain_codomain : simple_type -> (simple_type * simple_type) option

(** [term state depth ty] is a term of type [ty] of depth at most [depth]. *)
val term : Random.State.t -> int -> simple_type -> term

(** A term with every binder renamed at random from the pool, and its bound
    occurrences with it: alpha-equivalent to the original unless a new name
    captures a variable, which the reference decides. *)
val rebind : Random.State.t -> term -> term

(** Substitution by textual replacement, without renaming: it captures. *)
val naive_subst : (term * var) list -> term -> term

(** Type instantiation by rebuilding with every type instantiated and no
    renaming: a bound variable can capture a free one that becomes equal. *)
val naive_inst : (simple_type * type_variable) list -> term -> term

(** {1 The nameless reference} *)

(** Terms whose bound variables are indices counting enclosing binders. *)
type nameless =
  | Free of string * simple_type
  | Bound of int
  | Constant of string * simple_type
  | App of nameless * nameless
  | Lam of simple_type * nameless

(** The nameless form of a term. *)
val nameless : term -> nameless

(** Equality of nameless terms, comparing types by the kernel's equality. *)
val nameless_equal : nameless -> nameless -> bool

(** Alpha-equivalence, decided by the nameless forms. *)
val alpha_equivalent : term -> term -> bool

(** Substitution on the nameless form, which cannot capture. *)
val nameless_subst : (term * var) list -> term -> nameless

(** Type instantiation of the nameless form, which cannot capture. *)
val nameless_inst : (simple_type * type_variable) list -> term -> nameless

(** {1 Free variables} *)

(** The free variables of a term by a walk of its tree, independent of the
    kernel's summaries and caches, sorted by {!Kernel.term_compare}. *)
val reference_free_variables : term -> term list

(** Whether the filter every subterm of a term records of its free
    variables ({!Kernel.Summary}) holds the bit of every variable that
    {!reference_free_variables} finds free in it. [exact] and [over] count
    the subterms whose filter holds those bits alone and those whose
    filter holds more. *)
val summary_agrees : ?exact:int ref -> ?over:int ref -> term -> bool

(** {1 Display} *)

(** A type, fully bracketed. *)
val show_type : simple_type -> string

(** A term, fully bracketed, naming every variable with its type, so that a
    counterexample is legible without the printer. *)
val show : term -> string
