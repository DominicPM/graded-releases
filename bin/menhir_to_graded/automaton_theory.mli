(** The theories of the LR(1) automaton.

    The automaton's tables are tries keyed by state (see {!Codes}): each
    state's action, its gotos, its incoming symbol and what is known of the
    stack below it (see {!Annotations}). The states are split into blocks of
    consecutive states, each the subtrie at one key of a fixed depth, and
    each block's part of every table is a theory of its own,
    [prefix.Automaton.States.Part0j]. The theory [prefix.Automaton.Basic]
    joins the blocks into the whole tables, the automaton, and one parser for
    each of the grammar's entry points; the theory
    [prefix.Automaton.Certificate] joins the past states of the blocks with
    the state sets they name and the start symbols of the initial states into
    the certificate of safety; the umbrellas [prefix.Automaton.States.States] and
    [prefix.Automaton.Automaton] re-export them all.

    A state's action is a default reduction when Menhir reduces there
    without consulting the lookahead, and otherwise a row keyed by terminal
    code, a missing entry being a syntax error. Menhir's end-of-input
    pseudo-terminal [#] occurs only in default reductions, so the rows never
    need it. Many states share a row, so each distinct lookahead row and
    each distinct row of gotos is defined once, in
    [prefix.Automaton.ActionRows.PartNN] and [prefix.Automaton.GotoRows].
    A lookahead row belongs to a part of the block in which it first occurs.
    Parts are bounded by trie size. Each state block imports the parts that
    own the rows it uses. The umbrella [prefix.Automaton.ActionRows.ActionRows]
    re-exports the row parts. The safety certificate gathers the past states
    and state sets used to annotate the automaton. *)

(** [theories library model terminals codes ~nonterminals provenance] is the
    generated theories of the automaton, as [(path, text)] with the path
    relative to the generated directory, such as [Automaton/Part00.grd]. It
    fails with [Failure] when a state shifts or reduces on [#] other than by a
    default reduction. *)
val theories :
  Library.t ->
  Model.t ->
  Terminals.t ->
  Codes.t ->
  nonterminals:string array ->
  Theory_text.provenance ->
  (string * string) list

(** The Graded name of the parser of an entry point: its start symbol's Menhir
    name, as [implementation] or [parse_expression]. *)
val entry_name : Model.t -> Model.entry -> string
