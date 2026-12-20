(** Project a checked source CNF model into kernel clauses, then refute it
    through the shared native clausal replay. No solver result is trusted. *)
type t
(** Source-free immutable constructor/semantic evidence. *)

val create : control:Search_control.t -> signature:Kernel.signature ->
  Reflection_registry.entry -> t
(** The six clause-codec term roles plus [cnf_satisfies], [clause_satisfies],
    [cnf_unsatisfiable] and [valuation_atom] describe the source interpretation.
    Fact role [clausal_semantics] is the closed, independently quantified
    conjunction of CNF cons/nil, clause cons/nil, positive/negative literal,
    and unsatisfiable-definition equations, in that order. Its complete shape,
    types, signature and support are checked before any projection. Optional
    block roles [blocks_nil], [blocks_cons], [blocks_concat] and fact role
    [block_semantics] are admitted only as one complete, checked packet for
    {!prepare_blocks}; ordinary flat-CNF descriptors need none of them. *)

val unsatisfiable : t -> Kernel.term
(** The admitted source unsatisfiability operation, with its exact declaration
    identity and type. No evaluation or proof construction is performed. *)

val admit : control:Search_control.t -> signature:Kernel.signature -> bound:World.t -> t -> unit
(** Recheck the immutable interpretation's nominal evidence and grade in a
    receiving world without rebuilding its codec or changing any limits. *)

type prepared
(** One closed source CNF, a fresh arbitrary valuation/model assumption,
    and actual checked clauses with their private native numbering. *)

val prepare : control:Search_control.t -> signature:Kernel.signature ->
  bound:World.t -> numerals:Evaluation.numerals -> dimension:int ->
  t -> Kernel.term -> prepared
(** Read a closed normalized CNF with the bounded source decoder. Literal
    numbers are resource checks only: kernel atoms retain the original index
    terms. Capture each input clause's exact source-model premise; derive its
    refutation only if the checked certificate uses it during reconstruction.
    The returned native problem, not an independently numbered copy, must be
    searched. Clause width is bounded by the quotation depth (128); list
    traversal retains the preparing caller's budget/cancellation. Deferred
    proofs contain only immutable logical data and charge the reconstructing
    caller's work budget and cancellation observer. Source views/proofs belong
    only to this invocation. *)

val prepare_blocks : control:Search_control.t -> signature:Kernel.signature ->
  bound:World.t -> numerals:Evaluation.numerals -> dimension:int ->
  t -> equation:Kernel.thm -> prepared
(** Prepare an evaluated outer list of CNF blocks without first constructing
    or decoding its flattened CNF value. [equation] must be a closed checked
    equality from the original block-list term to a concrete constructor list.
    Each concrete head is decoded and projected independently, in order.

    The descriptor must provide term roles [blocks_nil], [blocks_cons] and
    [blocks_concat], and fact role [block_semantics]. The fact is the conjunction,
    in order, of satisfaction of the concatenated empty block list and the
    head/tail satisfaction equation for a concatenated cons. All roles, the
    equality, their grade, types and receiving signature are checked before
    projection. Reconstruction concludes unsatisfiability of [blocks_concat]
    applied to the original left side, never of an unproved native flattening.
    Work, cancellation and deferred clause-proof behavior are the same as for
    {!prepare}. *)

val problem : prepared -> Graded_solvers.Smt_engine.Logic.Propositional.SAT.Problem.problem_problem

val source_problem : prepared -> Graded_solvers.Smt_engine.Logic.Propositional.SAT.Problem.problem_problem
(** The normalized source CNF before kernel clauses sort literals and privately
    renumber atoms. This is untrusted structural data for comparing an external
    generated proposal with the exact checked source projection; search and
    replay must use {!problem}. *)

val reconstruct : control:Search_control.t -> prepared ->
  'a Clausal_refutation.certificate -> Kernel.thm
(** Kernel-replay the exact prepared clauses, discharge the sole model
    assumption, and universally generalise its valuation. Return the checked
    source unsatisfiability theorem, closed without hypotheses. Malformed
    traces, theory lemmas, foreign evidence and scope/grade violations refuse. *)
