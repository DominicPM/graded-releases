(** What the automaton knows of the stack below each state.

    When the automaton is in a state, the symbols on top of its stack are
    partly known: every kernel item [A → α . β] of the state says that the
    stack ends with [α], and these [α] are suffixes of one another, since
    they are all suffixes of every sentential form that leads to the state.
    The longest is known. Its last symbol is the state's incoming symbol,
    and the rest, nearest first, are the state's past symbols, Menhir's
    [past_symb_of_non_init_state] of Jourdan, Pottier and Leroy's validator.

    The past states are what is known of the states below: for a state with
    [n] past symbols, [n + 1] sets of states, nearest first. The first is the
    set of states with a transition into the state; each further one the set
    of states with a transition into a state of the one before. The last is
    so the set of states that a reduction popping the whole known suffix may
    uncover, whose goto must then be defined. *)

(** The past symbols of every state, by state, nearest first; empty for an initial state. *)
val past_symbols : Model.t -> Model.symbol list array

(** [past_states model past] is the past states of every state, by state, given
    its past symbols [past]; empty for an initial state. Each set is a sorted
    list of state numbers. *)
val past_states : Model.t -> Model.symbol list array -> int list list array
