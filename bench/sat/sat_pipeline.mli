(** The generated SAT solver run as a benchmark or fuzzing subject.

    {!engine} runs the solver on an instance's own clauses. {!tactic} runs
    the [sat] tactic's pipeline: the clauses become kernel assumptions over
    fresh [prop] variables [x1], [x2], ..., the solver searches the problem
    {!Clausal_refutation.prepare} numbers, and a refutation is replayed by
    {!Clausal_refutation.reconstruct}. Both stop at a harness deadline on a
    given clock, wall-clock or the process's processor time, checked in the
    solver's work hook and by the replay's cancellation; their times are on
    that clock. The solver's own fuel stays deterministic.

    Instances are read by the library's DIMACS reader
    ([Logic.Propositional.CNF.DIMACS.read]) as exported with the CDCL
    engine, and their clauses are those of the problem the library's SAT
    program solves ([Logic.Propositional.SAT.Program.problem_of]). *)

type problem = {
  variables : int;  (** The declared variable count [V]; variables are [1] … [V]. *)
  clauses : int list list;  (** The clauses in file order, literals as signed variables. *)
}

val read : string -> problem
(** Read a DIMACS file. Fails, naming the byte offset where reading stopped,
    on a missing or malformed header, an unexpected byte, an undeclared
    variable or an unterminated clause, and on a clause count differing
    from the header's. *)

val write : string -> problem -> unit
(** Write a problem in plain DIMACS, without the SATLIB trailer, for a
    reference solver. *)

type replay =
  | Accepted of { grade : string; hypotheses : int; seconds : float }
      (** The kernel derived falsity from input assumptions only, at [grade]. *)
  | Refused of { reason : string; seconds : float }
      (** The kernel did not derive it, for [reason]. *)
  | Unfinished of { seconds : float }
      (** The deadline came before the kernel finished: the refutation is
          neither accepted nor refused. *)

type answer =
  | Model of bool list  (** Values of the instance's variables [1] … [V], in order. *)
  | Refutation of { steps : Graded_wire.Json.t; replay : replay option }
      (** Certificate statistics, and the replay in {!tactic} runs. *)
  | Unknown
  | Timeout

type run = {
  answer : answer;
  seconds : float;  (** Search time. *)
  ticks : int;  (** Work-hook calls during search. *)
  prepare_seconds : float;  (** Kernel clause preparation in {!tactic} runs; zero otherwise. *)
}

val engine : clock:(unit -> float) -> fuel:int -> deadline:float -> problem -> run
val tactic : clock:(unit -> float) -> fuel:int -> deadline:float -> problem -> run

val satisfies : problem -> bool list -> bool
(** Whether the values satisfy every clause. *)
