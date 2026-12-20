(** The grammar and LR(1) automaton of a .cmly file, read with MenhirSdk.

    Menhir writes a .cmly file after it has expanded the grammar's
    parameterised nonterminals, inlined its [%inline] nonterminals and built
    the automaton, so the model is the grammar the automaton was built for:
    every nonterminal is a ground instance such as [list(attribute)], and
    every production and state is numbered as Menhir numbers it. The model
    keeps only what the generated theories state; semantic actions, types of
    nonterminals and source positions are not read.

    Menhir adds a start production [S' → S] for each entry point [S], with
    the start nonterminal [S'], and the pseudo-terminal [#], which stands for
    the end of the input in the reductions of states that reduce without
    consulting a lookahead token. A grammar may also use the special
    terminal [error]. *)

(** What a terminal is to Menhir. *)
type terminal_kind =
  | Regular  (** A token declared with [%token]. *)
  | Error  (** The [error] terminal of Menhir's error handling. *)
  | End  (** Menhir's pseudo-terminal [#], the end of the input. *)

(** A terminal of the grammar. *)
type terminal = {
  terminal_name : string;  (** The name declared with [%token], such as [LIDENT]. *)
  terminal_kind : terminal_kind;
  alias : string option;
      (** The concrete-syntax alias that follows the declaration, such as ["&&"],
          without its quotes. *)
  payload : string option;  (** The OCaml type of the token's semantic value, if it carries one. *)
}

(** A nonterminal of the grammar, after expansion. *)
type nonterminal = {
  nonterminal_name : string;  (** Menhir's name, such as [expr], [list(attribute)] or [implementation']. *)
  start : bool;  (** Whether it is the start nonterminal [S'] of an entry point. *)
}

(** A symbol of a right-hand side, by index. *)
type symbol = Terminal of int | Nonterminal of int

(** A production [lhs → rhs]. *)
type production = { lhs : int; rhs : symbol list }

(** A state of the LR(1) automaton. *)
type state = {
  incoming : symbol option;  (** The symbol every transition into the state reads; none for an initial state. *)
  shifts : (int * int) list;  (** The terminal transitions, as [(terminal, target)], by terminal. *)
  gotos : (int * int) list;  (** The nonterminal transitions, as [(nonterminal, target)], by nonterminal. *)
  default_reduction : int option;
      (** The production the state reduces without consulting the lookahead, if any. *)
  reductions : (int * int) list;
      (** The reductions on a lookahead, as [(terminal, production)], by terminal. A
          state with a default reduction has none. *)
  items : (int * int) list;
      (** The kernel LR(0) items of the state, as [(production, position of the dot)]. *)
}

(** An entry point: the start symbol [S] named by [%start], its start
    production [S' → S] and its initial state. *)
type entry = { entry_nonterminal : int; start_production : int; initial_state : int }

(** A grammar and its automaton. Terminals, nonterminals, productions and states
    are numbered from zero, in Menhir's order. *)
type t = {
  terminals : terminal array;
  nonterminals : nonterminal array;
  productions : production array;
  states : state array;
  entries : entry list;  (** In Menhir's order of the [%start] declarations. *)
}

(** [read path] reads the .cmly file [path]. It fails with [Failure] naming the
    file when MenhirSdk cannot decode it, when a state has both a default
    reduction and another action, or when a state has two actions for one
    terminal: the automaton must be deterministic, its conflicts resolved. *)
val read : string -> t
