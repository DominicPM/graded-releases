(** The theory of the grammar's tokens.

    It declares the datatype [token], with one constructor for each token of
    the grammar, in the order of the token table, taking as arguments the
    components of the token's value (see {!Payload_types}). Menhir's [error]
    terminal is not a token. *)

(** [theory terminals ~arguments ~owners provenance] is the text of the theory
    [prefix.Tokens], where [arguments] gives the argument types of each token's
    constructor, by the token's name, and [owners] the theories that own those
    types, as {!Payload_types.arguments} gives them. It fails with [Failure]
    when a token needs a curated sentence and has none. *)
val theory :
  Terminals.t -> arguments:(string * string list) list -> owners:string list -> Theory_text.provenance -> string
