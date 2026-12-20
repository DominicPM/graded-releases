(** Bounded, untrusted backward slicing of an already produced LRAT trace.
    This module constructs no theorem. Every retained inference must still
    pass the caller's kernel replayer. *)

type statistics = {
  scanned_steps : int;
  scanned_additions : int;
  replay_steps : int;
  (** Emitted steps, including additional last-use deletions. *)
  retained_additions : int;
  retired_additions : int;
  (** Learned entries retired before the final inference, after their last
      ordered hint use. This counts clauses, not additional deletion steps. *)
}

val slice : operation:string -> control:Search_control.t ->
  input_clauses:int -> atoms:int -> allow_theory:bool ->
  'a Graded_solvers.Smt_engine.Logic.Propositional.CNF.Proof.LRAT.step list ->
  'a Graded_solvers.Smt_engine.Logic.Propositional.CNF.Proof.LRAT.step list * statistics
(** Check consecutive addition IDs, literal bounds, chronological live hints
    and deletion ranges through the first empty clause. Keep its transitive
    dependencies, including every hint in its original order and multiplicity.
    Input IDs remain unchanged; retained learned IDs become consecutive above
    that prefix, and deletion lists are filtered and remapped in place in the
    chronology. Learned clauses are additionally deleted just after their
    last ordered hint use, unless that use is the final empty-clause inference.
    Input entries are never retired automatically. Explicit and duplicate
    deletions remain in order, except those of a clause already retired
    after its last use, which are dropped.

    Unused additions need not be semantically valid RUP inferences and unused
    theory callbacks are not invoked. Theory steps are structurally refused
    even when unused unless [allow_theory] is true. No claim about a theory
    payload or a retained RUP inference follows from successful slicing.

    Every scanned step and literal, hint and deletion position is charged to
    [control], so the request's work allowance and cancellation bound the
    scan; there is no separate slicing allowance. Malformed traces raise
    {!Refusal.Refused} labelled by [operation]. Work exhaustion, cancellation and
    arbitrary caller faults propagate without translation. All metadata and
    payload references are invocation-local. Last-use bookkeeping is bounded
    by the number of scanned steps, not identifier magnitude or a second hint
    graph; emitted retirement positions are bounded by the number of retained
    additions. This reduces live replay entries, not the native
    history held before the trace is returned or a derivation recorder's DAG. *)
