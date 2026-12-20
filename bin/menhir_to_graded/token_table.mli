(** The token table: the Graded constructor of every token of the grammar.

    The table has one row per token declared with [%token]: the token's name
    in the grammar ([AMPERAMPER]), the UpperCamelCase name of its Graded
    constructor ([AmpersandAmpersand]) and, optionally, a sentence that
    documents it. A token without a sentence is documented from its alias:
    an alias made of letters is a keyword ([The keyword `and`.]), any other
    a symbol ([The symbol `&&`.]). A token that carries a value, or has no
    alias, needs a sentence. *)

(** One row of the table. *)
type row = {
  token : string;  (** The token's name in the grammar. *)
  constructor : string;  (** The name of its Graded constructor. *)
  description : string option;  (** The curated documentation sentence, if any. *)
}

(** The rows of a table file, in file order. A malformed row, a repeated token
    or constructor, or a constructor that is not UpperCamelCase fails with the
    file and line. *)
val load : string -> row list

(** Whether a name is UpperCamelCase: an ASCII capital followed by letters and digits. *)
val upper_camel : string -> bool
