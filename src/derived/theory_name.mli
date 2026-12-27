(** The name of a theory, as distinct from the name of what a theory declares.
    It is spelt like any other qualified name, so that [Data.List.Basic] is
    read and written as usual, but a theory name and a constant's or fact's
    cannot be used for one another. A theory's name is also the namespace its
    declarations live in, and what a documentation reference calls it:
    {!to_ident} is that crossing. *)
type t

val of_ident : Ident.t -> t
(** The theory of this name, for a qualified name read from a source position
    where a theory is meant. *)

val to_ident : t -> Ident.t
(** The name as an identifier: the namespace of the theory's declarations. *)

val of_string : string -> t
(** Read a dotted path, as {!Ident.of_string}. *)

val of_string_opt : string -> t option
(** {!of_string}, with [None] for a string that is no dotted path. *)

val make : string list -> t
(** The theory with this path, as {!Ident.make}. *)

val namespace : t -> t
(** Check that every component can name a namespace, as {!Ident.namespace}. *)

val to_string : t -> string

val components : t -> string list

val equal : t -> t -> bool

val compare : t -> t -> int
(** As {!Ident.compare}. *)

val compare_spelling : t -> t -> int
(** As {!Ident.compare_spelling}: by the names as {!to_string} writes them. *)
