(** Rich, typed pattern presentations. These are syntax for checked case combinators, never an extension of
    the kernel's term language. *)
type pattern =
  | Variable of Definition_spec.variable
  | Constructor of Kernel.term * pattern list
  | And of pattern * pattern
      (** Internal conjunction used when an alias parameter binds a whole subpattern. No source spelling. *)
  | Or of pattern * pattern
  | As of pattern * Definition_spec.variable
  | When of pattern * Kernel.term
  | Literal of Kernel.term
      (** A closed literal, such as [42], ['a'] or ["sp"]: it matches a value
          its type's registered equality test finds equal to it
          ({!Literal_equality}). A literal binds nothing; in a constructor-only
          shape it stands as a wildcard. *)

type clause = { arguments : pattern list; guard : Kernel.term option; body : Kernel.term }
type t = { name : Ident.t; signature : Kernel.simple_type; clauses : clause list; context : Ident.t list }

val of_definition : Definition_spec.t -> t
val type_of : pattern -> Kernel.simple_type

val variables : pattern -> Definition_spec.variable list
(** The bindings exposed by a pattern, in order; an alternative exposes its left interface. *)

val terms : pattern -> Kernel.term list
val map_terms : (Kernel.term -> Kernel.term) -> pattern -> pattern
val map_types : (Kernel.simple_type * Kernel.type_variable) list -> pattern -> pattern
val representative : ?literals:int ref -> pattern -> Definition_spec.pattern
(** The constructor-only shape of a pattern: an alternative, alias or guard
    by its first part, and a literal by a wildcard numbered from [literals],
    which a clause's patterns share so that their wildcards are apart. *)

(* A constructor-only shape for declaration metadata, not a defining equation. *)
val metadata : t -> Definition_spec.t

val all_variables : pattern -> Definition_spec.variable list
(** Every binding occurrence, including both alternatives, for hygienic freshening. *)

val equal : pattern -> pattern -> bool

val has_literals : t -> bool
(** Whether a clause has a literal pattern anywhere among its arguments. *)
