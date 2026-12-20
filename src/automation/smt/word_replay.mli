(** Replay of the SMT engine's bit-blasting lemmas at the source words.

    A refutation that blasts bit-vector terms names a telescope of blasted
    entries ([Logic.SMT.BitVector.Theory.Blast.Certificate]), whose opaque
    entries stand for nodes of machine words ({!Machine_words}). Its replay
    reads the realizability of what the reference blaster blasts from the
    machine-words interface ([blast_satisfies]): the telescope is blasted in
    the kernel, and evaluated at the bitvectors of the opaque nodes' words,
    with the conversion of Booleans to bitvectors and the operations of the
    words opaque ({!Machine_words.opaque}), and the operators' laws of the
    words ({!Machine_words.laws}), those of the entries that read a word of
    a type no wider or of another type ({!Machine_words.cross_law}) and the
    interface's computation equations ([equations], such as a natural's
    digit by its remainder) giving every
    entry's value as the embedding of a source word, written as quotation
    reads it, or the bit of a comparison of them, and the widths of the
    opaque nodes are checked by [inputs_sized]. So there is an assignment
    [v] of the wires that satisfies the gate clauses and decodes each block
    to its entry's value.
    That assignment is declared as a fresh variable whose evidence is that
    existence, so no choice is made: each wire is the atom [lift (v n)] of
    its number [n], a gate clause is read off the satisfied list by the
    interface's CNF semantics ([clausal_semantics]), and a link holds since
    the wire's bit is the truth of its comparison ([linked_bit]), which the
    interface's comparison laws ([compare_]) read as the source proposition.
    Every replay is at grade [I]. *)

open Kernel

type t
(** The bit-blasting replay of one certificate: its fresh assignment of the
    wires, the evidence that one exists, and the clauses and links it
    satisfies. *)

val missing : Smt_terms.t -> string option
(** Why the bit-blasting lemmas and word equations of a quotation's
    certificates do not replay, if they do not: the quotation reads no
    machine words, or their interface
    binds no fact [blast_satisfies], [inputs_sized], [linked_bit] or
    [clausal_semantics], or no term [assignment] or [words_nil]. *)

val create :
  control:Search_control.t -> computation:Computation.environment -> context:term list -> bound:World.t ->
  avoid:term list -> Smt_terms.t -> term:(int -> term) ->
  Graded_solvers.Smt_engine.Logic.SMT.BitVector.Theory.Blast.Certificate.blast_certificate -> t
(** The replay of a telescope over a table whose positions have the terms
    that [term] gives, blasted within the certificate's wire bound as the
    checker blasts it, its assignment named apart from [avoid]. Nothing is
    computed until the evidence or a lemma is asked for. *)

val wire : t -> int -> term
(** The atom [lift (v n)] of the wire numbered [n]. *)

val decide_wire : t -> term -> thm option
(** [⊢ q ∨ ¬q] for the atom [q] of a wire, [lift (v n)], at grade [I], by
    the cases of the Boolean [v n] ([cases] of the Boolean datatype that
    quotation was given): at each constructor [c], [lift c ∨ ¬lift c]
    computes to [⊤]. [None] for any other atom, or without that datatype. *)

val fresh : t -> term * thm
(** The assignment [v] and the evidence [⊢ ∃v. P v] that the telescope is
    realized: [P v] is that [v] satisfies the gate clauses and decodes the
    blocks to the entries' values. *)

val lemma :
  t -> link_atom:(int -> term) ->
  Graded_solvers.Smt_engine.blast_lemma -> Clause.literal list -> thm
(** [lemma replay ~link_atom leaf clause] proves falsity from [P v] and the
    hypotheses of [clause], which holds the clause of the gate or link that
    [leaf] names; [link_atom a] is the atom of the variable [a] of a link.
    Refused with {!Refusal.Refused} for a link of an entry that is no equation
    or comparison of words, or a clause that is not refuted by its gate or
    link. *)

(** {1 Word rewriting}

    The preprocessor rewrites a word node by a word-level rule
    ([Logic.SMT.BitVector.Theory.Rewrite.Basic.rewrite_node]) and decides an
    equation of two words whose linear forms differ by a constant
    ([Logic.SMT.BitVector.Theory.Rewrite.Linear.decide_equation]). Such a
    step is replayed over a telescope of the nodes it reads, with an
    [Input] entry for every opaque word: the interface's [value_view_agrees]
    gives the agreement of the view of the telescope's values, computed at
    the embeddings of the words, with the assignment that reads them, so
    the rule keeps the value of the application ([rewrite_node_sound]) and
    the decision is the truth of the equation of the values
    ([decide_equation_sound]); the embedding is injective
    ([embed_injective]). Every word is written in normal form
    ({!Machine_words.normal}). *)

val word_step :
  node:(int -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node) ->
  Graded_solvers.Smt_engine.Logic.SMT.Preprocess.Certificate.rewrite_step -> bool
(** Whether a rewrite step rewrites a word, an equation of words, or a read
    at a word index, which may pass a store whose index the bit-vector
    theory decides different. *)

val equations :
  t -> node:(int -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node) ->
  Graded_solvers.Smt_engine.Logic.SMT.Preprocess.Certificate.rewrite_step list -> thm list
(** The equations of the word steps of an equivalence, in order, given the
    nodes of the extended table: [⊢ s = t'] for a step that rewrites a node
    to the node [t'], [s] the term that {!rewriting} by the earlier
    equations presents for the node, and [⊢ (x = y) = p] for one that
    decides the equation of the rewritten arguments to [p], [⊤] or [⊥],
    every word in normal form; a falsity is by the distinctness of the
    Boolean constructors among the quotation's datatypes
    ({!Smt_terms.datatypes}). A read step's equation is the walk of its
    rewritten read down the stores ({!Read_replay.walk}), passing a store
    whose index the bit-vector theory decides different from the read's.
    A node that quotation reads over words that
    are not subterms of its term, such as the amount of a shift by a
    narrower word's value resized to the width, has its equation through
    that reading, its operands rewritten by the earlier equations. A step
    that no rule rewrites keeps the application over the rewritten
    arguments and gives no equation when the rewriting of its arguments
    presents its result, and otherwise the equation of its reading.
    Refused with {!Refusal.Refused} for a step whose rule gives another node on the
    telescope than the step names. *)

val decided_equation :
  t -> node:(int -> Graded_solvers.Smt_engine.Logic.SMT.Terms.Table.node) -> int -> thm
(** [⊢ (x = y) = p] for the node at a position of the extended table that is
    an equation of two words whose linear forms decide it to [p], [⊤] or [⊥],
    as the bit-vector theory decides an equation that preprocessing did not
    see ([Logic.SMT.BitVector.Theory.Rewrite.Table.equation_truth]), by the
    decision's soundness as {!equations} reads a deciding step, every word in
    normal form. Refused with {!Refusal.Refused} for a node that is no equation of
    words. *)

val rewriting : t -> thm list -> Conversion.conversion
(** [⊢ t = t'], [t'] the normal form of [t] rewritten bottom up by the
    equations of {!equations} or {!decided_equation}. *)
