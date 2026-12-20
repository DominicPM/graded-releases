(** The positive numbers that key the automaton's tables.

    The tables are tries (see {!Trie_text}), so every terminal, nonterminal,
    production and state is a positive number. A terminal's code is its
    position in the token table, from 1, and a nonterminal's its position in
    the generated [nonterminal] datatype. A production's key is its number
    plus 1. A state's key is its number plus [2{^b}], for the least [b] at
    least 3 with [2{^b}] at least the number of states: every state's key
    then has [b + 1] binary digits, and the subtrie at the key [8 + j], for
    [j] below 8, holds the [j]-th of eight equal blocks of consecutive
    states, the block one theory of the automaton holds. *)

(** The codes of a grammar and automaton. *)
type t

(** [make model terminals] computes the codes. *)
val make : Model.t -> Terminals.t -> t

(** The code of the terminal with Menhir's number [index]. *)
val terminal : t -> int -> int

(** The code of the nonterminal with Menhir's number [index]. *)
val nonterminal : t -> int -> int

(** The nonterminals' Menhir numbers in the order of their codes: the start
    symbols in the order of their start productions, then the others by
    Menhir's name. *)
val nonterminal_order : t -> int list

(** The key of a production. *)
val production : int -> int

(** The key of a state. *)
val state : t -> int -> int

(** The state blocks: [(j, first, last)] for each block [j] that holds a state,
    with the numbers of its first and last states. Block [j] is the subtrie at
    the key [8 + j]. *)
val blocks : t -> (int * int * int) list
