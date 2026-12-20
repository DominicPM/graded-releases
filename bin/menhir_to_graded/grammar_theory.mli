(** The theory of the grammar: its terminals, nonterminals and productions.

    The terminals are the tokens without their values, together with
    Menhir's [error] terminal when the grammar uses it, and [kind] maps a
    token to its terminal. The nonterminals are those Menhir built the
    automaton for: the ground instances of the parameterised nonterminals,
    without the [%inline] ones, which Menhir has substituted, and with a
    start nonterminal [S'] for each entry point [S] (see {!Naming}).
    [terminal_code] and [nonterminal_code] give their codes (see {!Codes}).
    The productions are a trie keyed by Menhir's number of each production
    plus 1; the start production [S' → S] of each entry point is among them. *)

(** [theory library model terminals codes ~nonterminals ~arguments provenance]
    is the text of the theory [prefix.Grammar], where [nonterminals] gives the
    constructor of each nonterminal by Menhir's number and [arguments] the
    argument types of each token's constructor, by the token's name, as
    {!Payload_types.arguments} gives them. It fails with [Failure] when the
    start productions are not the first. *)
val theory :
  Library.t ->
  Model.t ->
  Terminals.t ->
  Codes.t ->
  nonterminals:string array ->
  arguments:(string * string list) list ->
  Theory_text.provenance ->
  string

(** [decoding_theory library terminals codes ~nonterminals provenance] is the
    text of the theory [prefix.Decoding]: [terminals_by_code] and
    [nonterminals_by_code], the terminals and nonterminals in tries keyed by
    their codes, from which the injectivity of [terminal_code] and
    [nonterminal_code] follows one symbol at a time. *)
val decoding_theory :
  Library.t -> Terminals.t -> Codes.t -> nonterminals:string array -> Theory_text.provenance -> string
