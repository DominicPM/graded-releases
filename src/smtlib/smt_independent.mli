(** The second check of an [unsat] answer: the engine's refutation judged by
    the certificate checker exported on its own ([Graded_solvers.Smt_checker],
    profile [smt_checker.toml]), whose arrays all stay persistent, so that it
    shares no in-place update, and no evaluation order, with the engine's
    export that produced the refutation and checked it first.

    The problem and the certificate cross between the two exports as terms:
    the engine's term codecs write them over a plain tree of constants and
    numerals, and the checker's codecs read them back. Neither export's code
    is trusted; the check guards against a defect of the engine's export, not
    of the code generator's lowering or the runtime mappings both share, nor
    of the front end that elaborated the problem. *)

module Generated = Graded_solvers.Smt_engine

type verdict =
  | Accepted  (** The checker accepts the certificate for the problem. *)
  | Refused  (** The checker rejects it. *)
  | Failed of string
      (** A codec could not carry the problem or the certificate across, for
          the reason given, so the checker judged nothing. *)
  | Stale of string
      (** The two exports were generated for different equations of a constant
          both hold, so the checker judged nothing: which, and the commands
          that regenerate them. *)

val problem : Generated.Logic.SMT.SMTLIB.Elaboration.Basic.problem ->
  Generated.Logic.SMT.SMTLIB.Elaboration.Basic.check_query -> Generated.Logic.SMT.Certificate.Check.problem
(** The problem the engine refutes for a query of a script, as
    [Logic.SMT.SMTLIB.Solve.engine_problem] states it: the script's term table
    and datatypes, the query's assertions and then its assumptions without
    repeats, in order, keeping the first of each, and the facts the query
    cites. *)

type judgement = {
  verdict : verdict;
  transfer_seconds : float;  (** Writing and reading the problem and the certificate. *)
  check_seconds : float;  (** The check itself. *)
}

val check : Generated.Logic.SMT.Certificate.Check.problem ->
  Generated.Logic.SMT.Terms.Table.node Generated.Logic.SMT.Certificate.Basic.certificate -> judgement
(** The independent checker's verdict on a certificate of a problem, with the
    processor seconds its parts took. Its work charges the work hook, so a
    caller's deadline bounds it; an exception the hook raises propagates. *)

val verdict_text : verdict -> string
(** ["accepted"], ["refused"], ["failed"] or ["stale"]. *)
