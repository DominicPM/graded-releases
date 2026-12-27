(** The terms of the Graded library that translations print, by their roles
    in the binding table ({!Library}), and the theories that own them, which
    the generated theories import. *)

(** The theories whose declarations the translated terms use, gathered
    since the last [reset_imports]. *)
val imports : unit -> string list

val reset_imports : unit -> unit

(** Import a theory, as a translation that uses one of its declarations
    does. *)
val require : string -> unit

(** Forget the imports that {!imports_here} lists, when the translation of a
    declaration starts or is begun again. *)
val restart_imports : unit -> unit

(** The theories whose declarations the translation of the current
    declaration uses, since {!restart_imports}. *)
val imports_here : unit -> string list

(** The imports gathered so far: calling the result restores them, for a
    declaration that is left out after its translation recorded more. *)
val save_imports : unit -> unit -> unit

(** Note that a role of the binding table is used, so that its owners are
    imported. *)
val use : string -> unit

(** The operator of a role, which must be the notation that the binding
    table gives the role; the role is used. *)
val operator : string -> Graded.operator -> Graded.operator

(** A library declaration, by its role, applied to arguments. *)
val library : string -> Graded.term list -> Graded.term

(** An infix operator of the library applied to two terms, by its role. *)
val infix : string -> Graded.operator -> Graded.term -> Graded.term -> Graded.term

(** A natural numeral. *)
val natural_literal : Nat_big_num.num -> Graded.term

(** Whether a name is a constructor: one of the model's or one of the
    library's that a generated theory uses. *)
val is_constructor : string -> bool

(** A pure computation of a value. *)
val pure : Graded.term -> Graded.term

(** The truth value [True] or [False], as the binding table names it; its
    role is used. *)
val truth : bool -> Graded.term

(** Which truth value a term is, if it is one that {!truth} writes. *)
val truth_value : Graded.term -> bool option

(** The pattern of a truth value; its role is used. *)
val truth_pattern : bool -> Graded.pattern

(** The negation, conjunction and disjunction of truth values. *)
val negated : Graded.term -> Graded.term

val both : Graded.term -> Graded.term -> Graded.term

val either : Graded.term -> Graded.term -> Graded.term

(** The zero word. *)
val word_zero : unit -> Graded.term

(** A word literal of binary digits, as Sail writes it: a one-digit word is
    the word ring's [0] or [1]. *)
val bits_literal : string -> Graded.term

(** The binary digits of a word literal, most significant first. *)
val literal_digits : string -> string option
