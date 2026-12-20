(** The wording shared by every reader's syntax errors, so that a theory, a
    proof, a fact expression and a term all say what they expected and what
    they found in the same way: [expected “)”, found “]”]. Messages are
    lowercase fragments, without a prefix naming the reader. *)

val quoted : string -> string
(** A spelling as a message quotes it, between curly double quotes. *)

val found : Lexer.token option -> string
(** What a reader found: a token's spelling quoted, or what the token is
    where that says more, as [a string literal]; [None] is the end of the
    input. *)

val listing : string list -> string
(** Alternatives joined as prose: [a], [a or b], [a, b or c]. *)

val expected : expected:string -> found:Lexer.token option -> string
(** [expected X, found Y], where [expected] is already worded, as
    [“)”] or [an identifier] is. *)

val unexpected : string -> string
(** A spelling that cannot stand where it is, as an unmatched closing
    bracket: [unexpected “)”]. *)

val greek_term_variable : string
(** What a reader says of a lowercase Greek letter where a term variable's
    name is expected: such a letter is always a type variable. *)

val unclosed : opening:string -> expected:string -> found:Lexer.token option -> string
(** A bracket left open, reported at its opening: [unclosed “(”: expected
    “)”, found the end of the input], as the grammar words it. *)
