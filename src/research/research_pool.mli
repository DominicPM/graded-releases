(** Permanent domains that run research work one piece at a time each, as
    the scheduler runs bounded operations' attempts and background jobs.
    Work pays neither for creating a domain nor for setting its minor heap
    ({!Graded.Domain_budget.spawn}), which stops every domain for a minor
    collection; a domain is started only when no member of the pool is
    idle.

    A pool keeps at most its [size] members. Work taken while every member
    is busy and the pool is full runs on a domain of its own that ends with
    that work. A member whose work its owner gives up on, as an attempt
    abandoned after ignoring its stop, is {e retired}: it leaves the pool at
    once, so that later work starts a member in its place, and ends when
    that work returns, without anyone waiting on it. A domain that has ended
    is joined by the pool's next {!take} or {!release}, which never waits on
    a domain still running work.

    Work runs with whatever domain-local state earlier work on the same
    domain left behind, as on any permanent worker: work that installs
    domain-local state restores it before returning. Each member waits for
    work at {!Graded.Domain_budget.idle}, which drops the domain's
    recomputable caches. *)

type t

val create : size:int -> t
(** A pool that keeps at most [size] members, none started yet. Raises
    [Invalid_argument] unless [size] is positive. *)

type worker
(** One piece of work's claim on a domain of a pool: taken, then given its
    work, which it runs to completion. *)

val take : t -> worker
(** An idle member, or, when none is idle, a newly started domain, which
    joins the pool while it has fewer than its [size] members. Raises what
    {!Graded.Domain_budget.spawn} raises when the domain cannot be started,
    the pool's members and counts unchanged. *)

val give : worker -> (unit -> unit) -> unit
(** [give worker work] hands [work] to the worker's domain, which starts it
    at once. It allocates nothing once the work is published, so either the
    domain runs the work or [give] raises before publishing it. Raises
    {!Internal_error.Violated} if the worker's domain ended while it waited to
    be given work, as when an interrupt reached it, and [Invalid_argument] if the
    worker has already been given work or put back. *)

val put_back : worker -> unit
(** Return a worker that was taken but never given work: its member is idle
    again, and a domain beyond the pool's [size] ends. Raises
    [Invalid_argument] if the worker has been given work. *)

val finished : worker -> bool
(** Whether the worker's work has returned, or the worker was put back. *)

val await : worker -> unit
(** Wait until the worker's work has returned, and raise what it raised,
    with its backtrace. By then its member is idle again, or its domain is
    ending. Raises [Invalid_argument] if the worker was neither given work
    nor put back. *)

val retire : worker -> unit
(** The worker's domain leaves the pool while its work still runs, and ends
    once the work returns. It never waits for the work. Retiring a worker
    whose work has returned, or one already retired, does nothing. Raises
    [Invalid_argument] if the worker has not been given work. *)

val release : t -> unit
(** End every idle member and join it, and join every domain that has ended;
    members still running work are retired. It waits for no work. Work
    taken later starts new members. *)

type usage = {
  members : int;  (** Domains belonging to the pool: idle, taken or running work. *)
  idle : int;  (** Members waiting for work. *)
  retired : int;  (** Domains outside the pool still running work: retired members and those beyond its [size]. *)
  started : int;  (** Domains the pool has ever started, each of which set its minor heap once. *)
}

val usage : t -> usage
(** The pool's domains now. *)
