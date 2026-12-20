(** The type table: how the OCaml types of token values are written in Graded.

    A token declared [%token <string * char option> INT] carries an OCaml
    value of the type between the angle brackets. Its Graded constructor
    takes one argument for each component of the product, each OCaml type
    rewritten through the table: with the rows [string ↦ string],
    [char ↦ char] and [option ↦ maybe], [INT] becomes
    [IntegerLiteral string (maybe char)].

    The table has one row per OCaml type or type constructor: its OCaml name
    ([string], [option], [Location.t]), its number of parameters, the Graded
    type or type constructor that stands for it, and the theories that own
    that Graded name, comma separated (empty or absent for the prelude). One OCaml type
    may stand for different things in different tokens, as an OCaml [string]
    holds the text of an identifier but the bytes of a string literal's
    contents, so a row may instead name one component of one token, as
    [STRING/1] for the first component of [STRING]'s value; it has no
    parameters and gives that whole component's Graded type, in preference to
    the rows of its OCaml types. A row whose Graded column is [-] erases the
    type: a component of that type is left out of the constructor's
    arguments, as a source location would be by a table for tokens that
    record none. Only a whole component may be erased. The generator names no
    Graded type itself; an OCaml type missing from the table is an error. *)

(** One row of the table. *)
type row = {
  ocaml : string;  (** The OCaml type or type constructor, such as [option], or a component such as [STRING/1]. *)
  arity : int;  (** Its number of type parameters. *)
  graded : string option;  (** Its Graded counterpart; [None] erases it. *)
  owners : string list;  (** The theories that own the Graded name. *)
}

(** The rows of a table file. A malformed row, a repeated OCaml name, or a
    component row with parameters fails with the file and line. *)
val load : string -> row list

(** [arguments table tokens] gives, for each [(token, payload)] of [tokens],
    a token and the OCaml type of its value, the Graded types of its
    constructor's arguments: one per component of the product that is not
    erased. It also gives the theories that all of them need, in order of
    first use and without repetition. It fails with [Failure] on an OCaml
    type it cannot read, a type the table lacks, a type constructor applied
    to the wrong number of arguments, an erased type inside another type, or
    a component row that names no component of the given tokens. *)
val arguments : row list -> (string * string) list -> (string * string list) list * string list
