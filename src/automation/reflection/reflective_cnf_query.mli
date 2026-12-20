(** Checked evaluation of compact source queries followed by kernel clausal
    refutation. Compiler records and expanded CNFs are not parameters of the
    consumer's source soundness theorem. *)

type prepared
(** Invocation-owned logical evidence and the exact private native problem.
    No evaluator, request callback or source snapshot is retained. *)

val prepare : ?limit:int -> Computation.environment -> equations:Kernel.thm list ->
  bound:World.t -> dimension:int -> Reflective_cnf.t -> Kernel.term -> prepared
(** Evaluate the exact closed source CNF term under the supplied checked
    equations, then prepare its actual normalized clauses. [dimension] is
    only a resource proposal: every decoded source index must lie below it;
    native variables are numbered by the prepared clauses themselves.
    The evaluation is closed and hypothesis-free at [bound]. Caller faults,
    cancellation and computation/work limits propagate unchanged. *)

val problem : prepared -> Graded_solvers.Smt_engine.Logic.Propositional.SAT.Problem.problem_problem

val reconstruct : control:Search_control.t -> signature:Kernel.signature ->
  bound:World.t -> prepared -> 'a Clausal_refutation.certificate -> Kernel.thm
(** Replay against the exact prepared problem, then transport unsatisfiability
    back along the checked CNF equation. Return a closed theorem about the
    original compact query term. Check receiving nominal declarations and
    grade before replay and certify the exact final source proposition. *)
