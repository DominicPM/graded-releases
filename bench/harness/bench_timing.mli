(** The time limits of a benchmark run: the deadline its solver is given,
    the clock that deadline is read on, and the kill of each instance's
    process.

    A run is timed by wall-clock time, or with [--processor-time] by the
    processor time of each instance's own process, so that a loaded machine
    neither shortens nor lengthens it. The limits belong to the harness: the
    solvers keep their deterministic budgets.

    Options:
    - [--timeout S]: the deadline the solver is given (default per bench).
    - [--processor-time]: the deadline counts the instance's processor time,
      and its record's [seconds] is that time. The kernel stops the process
      once its processor time reaches two timeouts and 10 seconds, and the
      bench's audit bound.
    - [--kill-after S]: without [--processor-time], the wall time after which
      an instance's process is killed (default three timeouts and 30 s, and
      the bench's audit bound).
    - [--wall-backstop S]: with [--processor-time], the wall time after which
      a process is killed whatever its processor time, a safety net against a
      hung process only (default 100 timeouts, at least an hour).

    The two wall-clock options belong to one mode each, and the other mode
    refuses them, so that neither is taken for the other. *)

type t

val default : timeout:float -> t
(** Wall-clock timing with the given deadline and the default kill. *)

val parse : t -> string list -> (t * string list) option
(** [parse timing arguments] reads one of the options above from the front
    of [arguments] and returns the rest, or [None] when they start with
    none of them. *)

val usage : string
(** The options' synopsis, for a bench's usage line. *)

val conflict : t -> string option
(** Why the options conflict, if they do: [--kill-after] with
    [--processor-time], or [--wall-backstop] without it. *)

val timeout : t -> float
(** The deadline given to the solver. *)

val clock : t -> unit -> float
(** The clock the deadline is read on: [Unix.gettimeofday], or the
    process's own processor time ({!Bench_pool.processor_seconds}). *)

val limit : ?audit:float -> t -> Bench_pool.limit
(** The pool's limit on each instance's process, allowing [audit] seconds
    more (none by default) for the bench's own check of an answer after the
    deadline, such as the SMT bench's independent check of a refutation. *)
