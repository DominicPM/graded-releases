(** Where bounded research operations run: the workspace's capacity, each
    operation's attempt on a pooled domain of its own, and background jobs. *)
type t

val create : ?clock:(unit -> float) -> ?history:string -> grace:float -> capacity:int -> unit -> t
(** An operation still running its grace after its limit or cancellation
    is abandoned: [grace] seconds and a hundredth of its limit, within half
    a minute, and never less than [grace]. [capacity] is the number of
    independent operations that may run concurrently, at most
    {!Graded.Domain_budget.operations}; raises [Invalid_argument] beyond it.
    [history] names a file in which how long each tool's operations ran
    ({!observe}) persists across servers: read now, if it exists and is
    well formed, and rewritten by renaming a temporary file beside it at
    most every ten seconds after operations end. A failure to save it is
    reported on standard error and otherwise ignored. [clock] reads the
    seconds on which the scheduler accounts how long operations waited and
    ran, from which it estimates waits, refuses calls and starts a job's
    limit at its admission; by default the monotonic clock, while a test
    gives one of its own so that its estimates do not depend on the load
    of the machine. *)

val grace : t -> float
(** The [grace] the scheduler was created with, the least any operation is
    given. *)

val connection_capacity : int -> competitors:int -> int
(** The operations one connection may run at once, of a capacity, while
    this many other connections compete for it ({!attach}): all of it for
    a lone connection, and otherwise half of it, and at least one, so that no connection holds every slot while another may
    want one. A connection's
    abandoned operations still running count among them, but never so as to
    leave it no operation at all. *)

val attach : ?admit:(unit -> unit) -> t -> Research_owner.t -> unit
(** [admit] runs under the scheduler lock after preparing the attached-owner
    replacement and before pointer-only publication. It may atomically open a
    handle session, in scheduler-to-handles lock order; it must not re-enter
    the scheduler. It must return without further allocation after publishing
    external ownership. If it raises, no scheduler owner is attached.

    The owner's connection is open: it competes for capacity from now on
    while it has operations running or queued, and for two minutes after it
    attached or its latest operation ended, so that an agent between calls
    keeps its share, but a connection left open and idle, as an editor's
    or a finished agent's, does not halve the capacity of one at work. *)

val detach : t -> Research_owner.t -> unit
(** The owner's connection has closed. *)

val max_jobs : int
(** Background jobs that may run, or wait to run, at once:
    {!Graded.Domain_budget.jobs}. *)

val status : t -> owner:Research_owner.t -> (string * Graded_wire.Json.t) list
(** [operationCapacity], [stepCapacity], [activeOperations], [queuedOperations], [reservedSteps] and
    [workspaceAbandonedOperations] across the workspace; [connectionCapacity],
    the operations the owner may run at once now, all of them while no other
    connection competes for them ({!attach});
    [abandonedOperations],
    the owner's abandoned operations still running; [operations]: the
    owner's running and queued operations, each with its [tool], [state],
    queue [position], [waitedSeconds] in the queue, [waitingFor], what it
    waits for now other than capacity, such as ["the editor's check of
    Top"], where it waits, and [progress]; [workspaceOperations]: every
    connection's operations alike, marked [own] or not, without the
    [progress] of others'; and [typicalSeconds]: by tool, how long its
    latest operations typically ran, which estimates of a wait draw on.
    The counts and operations are read at one moment; what each operation
    waits for and its progress are read just after, outside the scheduler's
    lock, so that a large progress report does not hold up admissions. *)

val observe : t -> tool:string -> seconds:float -> unit
(** Record that an operation of [tool] ran for [seconds] once admitted, as
    each operation's end does. The estimates of a wait draw on each tool's
    latest sixteen, by their median; a tool none of whose operations has
    ended, here or in the [history] the scheduler was created with, is
    taken to run a fixed prior for the tool, erring long, and a call's
    default limit, {!Research_budget.default_seconds}, for a tool without
    one. *)

type load = {
  capacity : int;  (** Operations that may run at once. *)
  active : int;  (** Operations running. *)
  queued : int;  (** Operations waiting for a place. *)
  share : int;  (** The operations the owner may run at once now ({!connection_capacity}). *)
  own_running : int;  (** The owner's operations running. *)
  own_queued : int;  (** The owner's operations waiting for a place. *)
  own_abandoned : int;  (** The owner's abandoned operations still running. *)
  abandoned : int;
      (** Every owner's abandoned operations still running, each holding a
          place and a domain until it ends. *)
  waits : string list;
      (** What the running operations wait for now other than capacity, one
          entry a wait, as ["the editor's check of Top"]. *)
  estimated_wait : float;
      (** Seconds an operation of the owner submitted now would wait for a
          place: until both a place of the workspace, of those the abandoned
          operations leave, and one of the owner's share, less its abandoned
          operations, are free for it. The running operations hold them for
          what their tools typically take beyond what they have run
          ({!observe}), but at least half as long again as they have run and
          at most until their limit and grace pass; the queued ones then take
          them in turn, each for its tool's typical time. None while a place
          is free. *)
}

val load : t -> owner:Research_owner.t -> load
(** The scheduler's load now, as the owner sees it. *)

val idle : t -> bool
(** Whether no operation runs, waits or is abandoned but still running, and
    no job runs. *)

val available : t -> bool
(** Whether fewer than {!Graded.Domain_budget.abandoned} abandoned
    operations still run, so that bounded operations are accepted. *)

type attempt
(** One run of a bounded operation. While it runs, its
    {!Research_attempt.t} is {!Research_attempt.current} on its domain. *)

val stopping : attempt -> bool
(** Whether the attempt has been told to stop: its limit passed or its
    caller cancelled it. *)

val abandoned : attempt -> bool
(** Whether the attempt has been abandoned, so that whatever it still
    produces is discarded. *)

val set_progress : attempt -> (unit -> Graded_wire.Json.t) -> unit
(** What the attempt is doing, as status reports it to its owner: read when
    asked, so that times in it are current. Raises [Graded.Search_control.Cancelled]
    after retirement; a late callback cannot reopen the retired cell. *)

type wait =
  | Processor  (** For a processor: a theory of the attempt's load is queued in the theory pool. *)
  | Work  (** For other work: the theory lock, or another load's check of a theory. *)

val waiting_for : attempt -> key:string -> wait -> string -> unit
(** The attempt has begun a wait of the kind given for what the text
    describes, as ["the editor's check of Top"] or ["a free processor to
    check Top"]: under [key] [""] for the theory lock, or under a theory's
    name for another load's check of that theory or for a processor to
    check it. *)

val stopped_waiting : attempt -> key:string -> unit
(** The attempt has stopped the wait under [key], if it was waiting. *)

val waiting : attempt -> string list
(** What the attempt is waiting for now. *)

val heartbeat_interval : float
(** Seconds between the heartbeats of an operation's caller: 5. *)

type job
(** A bounded operation submitted to run in the background. *)

val run : ?on_stop:(unit -> unit) -> ?heartbeat:(admitted:bool -> counted:float -> unit) -> ?complete:(Research_attempt.t -> unit) ->
  ?job:job -> ?spent:float -> ?indeterminate:string -> t -> owner:Research_owner.t -> tool:string ->
  steps:int -> seconds:int -> cancelled:(unit -> bool) -> discard:(Research_attempt.t -> unit) -> (attempt -> 'a) -> 'a
(** Queue the operation of [owner] reserving [steps], and once it is admitted
    run the work on a domain of the process's attempt pool ({!Research_pool}),
    which every scheduler shares and which keeps
    {!Graded.Domain_budget.operations} domains between operations, and wait
    for it. Operations are admitted
    while fewer than the scheduler's configured capacity run, the abandoned
    operations still running counted among them unless nothing else runs,
    fewer than
    {!connection_capacity} of it run for their owner, its abandoned
    operations still running counted among them unless it runs nothing else,
    and their steps fit within
    the shared pool of one maximum operation budget per slot; owners take turns, and each owner's operations are
    admitted in the order submitted. A queued operation is woken by its
    admission, and otherwise only looks every twentieth of a second whether
    [cancelled] answers or its limit has passed. An operation still queued
    when [cancelled] answers is answered with {!Tool_failure.Failed}
    ([research.cancelled]).
    While {!Graded.Domain_budget.abandoned} abandoned operations of all
    owners still run, an operation is refused at once as
    [research.unavailable], which may be retried.

    A call, unless it runs for a [job], has [seconds] counted from its
    submission, less the [spent] seconds (by default none) it already took
    before it was submitted, such as waiting for a call worker: one still queued when they have passed is answered as
    [research.timeout], and one that must queue, and would by {!load}'s
    estimate wait so long for a place, the operations ahead of it in turn
    counted in place of all those queued, that the wait and its tool's
    typical time exceed [seconds], is refused at once as
    [capacity.saturated], with [retry_after] the seconds until the
    estimated wait would leave it its tool's typical time, or until a place
    would be free if that is beyond its limit. An operation of a [job] waits
    its turn however long the queue, and has [seconds] counted from the
    moment it was admitted; the job's polls follow it ({!job_status}).

    A timeout's message says how
    much of a call's time went to waiting for capacity; for how long some of
    its theories were queued for a processor, and the theory that waited
    longest; for how long some wait on other work (the theory lock, other
    loads' checks) was under way, and the longest such wait; and what it
    still waits for.
    Past [seconds] or once
    [cancelled] answers, the attempt is told to stop, which its work observes
    through {!stopping}, and [on_stop] is called to wake it from any wait
    that observes cancellation only when woken; one that has not stopped its
    grace ({!create}) later is
    abandoned and its caller answered at once with {!Tool_failure.Failed}
    ([research.timeout] or [research.cancelled]). Such a failure says that
    input handles are preserved and that anything an abandoned attempt
    still produces is discarded, unless the work has effects of its own that
    it may have made, or an abandoned attempt may still make, before it
    stops, as an application writing files has: then it says that the
    outcome is indeterminate and gives the advice [indeterminate]. [discard] is called with
    the attempt when its work fails, when it is abandoned, and again when an
    abandoned attempt finally ends. [complete] is called once after successful
    work has been joined and retired, to drop attempt bookkeeping while retaining
    its result. Publication and retirement failures release scheduler ownership
    before propagating; a result whose retirement fails is discarded rather
    than completed. Fairness metadata is prepared before admission publication;
    retirement unlinks nodes, releases counters and closes callbacks before
    optional statistics allocation.
    An admitted operation for which no pooled domain is idle and none can be
    started is answered with {!Tool_failure.Failed} ([capacity], which may
    be retried).
    Wake-pipe ownership is guarded before descriptor metadata is allocated.
    A pooled domain is given the work only once the parent owns it; a failed
    handoff puts it back unused without entering user work. An abandoned
    attempt's domain leaves the pool at once, so that later operations start
    one in its place, and ends when its work does: nothing waits on it.
    Unexpected parent setup, heartbeat or wake-callback failures stop the
    attempt and either await its domain if its work has finished or abandon
    it at once, counting it against the ordinary abandonment quota.
    These counter updates allocate nothing. The wake callback is attempted
    at most once. Worker completion follows request-local restoration, writer
    closure and abandoned-output rollback; those cleanup failures cannot skip
    completion accounting. Normal cancellation still observes [grace].
    [heartbeat] is called on the caller's
    domain every {!heartbeat_interval} seconds while the operation is queued
    ([~admitted:false]) or running ([~admitted:true]), with the seconds
    [counted] towards its limit on the clock that enforces it: for a call,
    those it [spent] before and those since; for a job, none until it is
    admitted and those since. *)

val release_domains : unit -> unit
(** End every idle pooled attempt and job domain and join it, and join each
    that has ended; those still running work leave their pool and end with
    it, without anyone waiting on them. Later operations and jobs start new
    ones. A server calls this as it closes. *)

val start_job : ?admit:(job -> unit) -> ?retain:(Graded_wire.Json.t -> unit) ->
  ?before_start_commit:(unit -> unit) -> t -> (job -> (Graded_wire.Json.t, Tool_failure.t) result) -> job
(** [admit] reserves ownership before any job work can run; refusal takes
    no domain. Callers must roll back their admission if this function raises.
    The job slot is reserved before admission and before a domain is taken
    from the process's job pool, both of which run outside the scheduler
    lock. The domain is given the work only once the parent commits
    ownership; a failed handoff puts it back unused, releasing the slot
    exactly once.
    [before_start_commit] is a constructor-only fault-injection checkpoint,
    outside all scheduler locks, before the domain is given the work.
    It defaults to doing nothing and has no MCP parameter.
    [retain] defaults to doing nothing and runs without the scheduler lock
    before publishing a terminal payload, after the 1 MiB encoded-size check.
    The server uses it to charge resident JSON storage to its owning handle.
    A refused payload is never stored; cancellation, exhaustion and callback
    faults instead publish a compact terminal failure within the initial
    reservation. The optional terminal value is allocated before [retain],
    so successful retention is followed only by non-allocating publication.
    Run the work on a domain of the process's job pool ({!Research_pool}),
    which every scheduler shares and which keeps {!Graded.Domain_budget.jobs}
    domains between jobs, where the operations it runs with
    [~job] queue for capacity as the job's ({!run}). An exception the work
    raises becomes the job's failure,
    as {!Tool_failure.of_exception} describes it. Cancellation becomes a
    terminal [research.cancelled] failure, and exhausted memory a
    [resource.memory_exhausted] one; [Sys.Break] marks the job finished and
    propagates when it is joined.
    Raises {!Tool_failure.Failed} when {!max_jobs} jobs already run
    ([job.limit]) or no pooled domain is idle and none can be started
    ([capacity]); neither counts the job, and either may be retried. *)

val cancel_job : job -> unit
(** Ask a running job to stop. A finished job is left as it ended, so its
    status stays the one it reached and its [cancellationRequested] false,
    however close the request comes to the job's end. *)

val job_cancelled : job -> bool
(** Whether a cancellation was asked for while the job ran. *)

val set_job_progress : job -> (unit -> Graded_wire.Json.t) -> unit
(** What the job is doing, as its polls report it: read when asked, so that
    times in it are current. Ignored once the job has finished. *)

val job_running : job -> bool
(** Whether the job has yet to publish its result. *)

val join_job : job -> unit
(** Wait until a finished job's work has returned its domain to the pool,
    and raise what the work raised; a running job is left alone. *)

val await_job : job -> seconds:float -> cancelled:(unit -> bool) -> unit
(** Wait until the job has finished, [seconds] have passed or [cancelled]
    answers, whichever is first. The job's end wakes the wait at once;
    [cancelled] is asked every twentieth of a second. *)

val stop_jobs : job list -> unit
(** Cancel the jobs, then await each one's work, even when another's raises:
    the first exception a job's work ended with, or the first [Sys.Break],
    is raised once every job's work has returned, and any other is reported
    on standard error. *)

val job_status : string -> job -> Graded_wire.Json.t
(** A job's handle; its [status]: [running], or the terminal [completed],
    [failed] or [cancelled] it reached, a failure being [cancelled] exactly
    when its code is [research.cancelled]; its [state]: while it runs,
    [queued] while its operation waits for a place, [running], [stopping]
    once its operation has been told to stop and [abandoned] once that
    operation has outlived its grace, and once finished its [status];
    [cancellationRequested]; and [elapsedSeconds] since its submission.
    While its operation runs or waits it also gives, in seconds after the
    job's submission like [elapsedSeconds], [queuedSeconds], how long the
    operation waited or has waited for a place, and once admitted
    [admittedSeconds], [limitSeconds] and [deadlineSeconds], when its limit
    passes and it is told to stop; and [waitingFor], what it waits for now
    other than capacity. Once its last operation, or the job, has ended,
    it keeps giving that operation's times. Then its [progress], which while it is queued and
    has reported nothing says so, and once finished its [result] or
    [failure]. Terminal results are bounded to 1 MiB; terminal jobs release
    progress callbacks. *)

module For_test : sig
  type checkpoint = Queued | Before_admission | Admitted | Retired
    | Pipe_created | Pipe_ready | Worker_taken | Worker_started | Parent_waiting
  val with_checkpoint : (checkpoint -> unit) -> (unit -> 'a) -> 'a
  (** Scoped operation publication/retirement fault checkpoints, captured per
      operation. Queuing/admission/retirement checkpoints run under its lock
      and must not block or reenter it. Pipe/worker/parent checkpoints run
      unlocked; they may synchronize only with independent test gates.
      [Worker_taken] runs on the caller once a pooled domain has been taken
      and before it is given the work, [Worker_started] on that domain before
      the work, and [Parent_waiting] on the caller once the work has been
      given. No MCP parameter or global request registry. [Retired] runs
      after unlinking, counter release and callback closure, before optional
      statistics. *)

  val attempt_domains : unit -> Research_pool.usage
  (** The attempt pool's domains now. *)

  val job_domains : unit -> Research_pool.usage
  (** The job pool's domains now. *)
end
