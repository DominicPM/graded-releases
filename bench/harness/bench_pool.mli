(** Independent benchmark tasks in forked worker processes.

    Each task runs in its own child process, so a crash, a stack overflow or
    a runaway allocation in one instance cannot disturb the others or the
    harness, and each child's peak heap is its own. Wall-clock and
    processor-time limits here belong to the harness only: solvers keep
    their deterministic budgets. *)

val processor_seconds : unit -> float
(** The user and system processor time this process has used. In a child
    of {!run} that is the time its task has used, so that a deadline on it
    does not depend on the load of the machine. *)

type limit =
  | Wall of float
      (** A child still running this many seconds after it started is
          killed, and reported as [{"answer": "killed", "limit": "wall"}]. *)
  | Processor of { stop : float; backstop : float }
      (** The kernel stops a child once its processor time reaches [stop]
          seconds (a one-shot [ITIMER_PROF] timer, whose signal terminates
          it), and the child is reported as
          [{"answer": "killed", "limit": "processor"}]. On a loaded machine a
          child may wait to run for much longer than it runs, so wall time
          does not decide here: [backstop] is a wall-clock safety net against
          a hung child only. A child still running [backstop] seconds after
          it started is killed and reported as
          [{"answer": "killed", "limit": "wall-backstop",
            "processor_seconds": s}]: a run that its processor-time limit did
          not decide, to be rerun rather than counted as unsolved. *)

val run : jobs:int -> limit:limit ->
  task:('a -> Graded_wire.Json.t) -> on_result:('a -> Graded_wire.Json.t -> unit) ->
  'a list -> unit
(** [run ~jobs ~limit ~task ~on_result inputs] evaluates [task] on every
    input in a child process, at most [jobs] at a time, and passes each
    child's JSON result to [on_result] in completion order. A child is
    killed at its [limit]; a child that exits without a result is reported
    as [{"answer": "crashed", "status": ...}].

    A child's object result gains a field ["core_usage"] where the host can
    report it (macOS 13 and later): its process's processor seconds, the
    seconds of them on performance cores and their share, and the
    instructions it retired and its cycles. On a machine with performance
    and efficiency cores the processor time of the same work grows with
    the share spent on efficiency cores, which rises with the load, so the
    instructions retired and a task's own step counts are the measures of
    work that stay comparable across runs. *)
