(** The grammar's terminals, paired with their rows of the token table.

    Every token declared with [%token] needs a row. So does Menhir's [error]
    terminal when the grammar uses it: it is a terminal of the grammar and
    of the automaton but no token, since no lexer produces it, and the
    table gives its Graded constructor and documentation like any other's.
    Menhir's pseudo-terminal [#], the end of the input in the reductions
    that do not consult a lookahead, has no row and is not a terminal of the
    generated grammar. *)

(** A terminal of the generated grammar. *)
type terminal = {
  index : int;  (** Menhir's number of the terminal. *)
  row : Token_table.row;
  alias : string option;  (** Its alias in the grammar, if any. *)
  payload : string option;  (** The OCaml type of the value it carries, if any. *)
  token : bool;  (** Whether it is a token, and not [error]. *)
}

(** The terminals, in the order of the token table. *)
type t = terminal list

(** [make model table] pairs every terminal of [model] but [#] with its row.
    It fails with [Failure] when a terminal has no row or a row names no
    terminal of the grammar. *)
val make : Model.t -> Token_table.row list -> t

(** The Graded constructor of the terminal with Menhir's number [index]. It
    fails with [Failure] on [#]. *)
val constructor : t -> int -> string

(** The Graded constructor of a terminal by its name in the grammar, if it has one. *)
val constructor_of_name : t -> string -> string option

(** [summary terminal] is the sentence that documents a terminal: its curated
    sentence, or else one made from its alias, as {!Token_table} describes. It
    fails with [Failure] when the terminal carries a value or has no alias and
    the table gives no sentence. *)
val summary : terminal -> string
