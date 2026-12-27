(** Load-scoped, bounded dependency scheduling. Callbacks run on the calling
    domain. Work runs on worker domains when [jobs > 1] and there is more
    than one theory; otherwise it runs directly on the caller. Worker domains
    are shared by all loads and live as long as the process. At most
    {!Domain_budget.cores} of them run work at once, however many loads
    share them, since checking is bound by the processor; work beyond those
    waits for one. A worker whose work waits for something other than the
    processor ({!blocking}) is not counted meanwhile, and another may be
    spawned in its place, up to {!Domain_budget.theory_workers} in all.
    While memory is pressured ({!Runtime_memory.pressured}: live data near a
    budget or near exhausting the host, or a footprint at its backstop), a
    worker takes new work only when no other runs any: each check holds what
    it builds until it finishes, so under pressure the pool finishes what it
    started one task at a time rather than starting more. A footprint below
    the backstop ({!Runtime_memory.footprint_pressured}) never holds work
    back. Pressure is read whenever a worker looks for work; a worker held
    back looks again when a task finishes or work is queued, and four times
    a second, each time first relieving the pressure as
    {!Runtime_memory.reclaim} may. A footprint at its backstop that
    {!Runtime_memory.retaining} the free space of a passed peak is not
    relieved by one task at a time, since with one always running no domain
    is ever idle for a compaction: the pool then drains, admitting nothing
    until the tasks under way finish, and compacts once no domain computes,
    or gives the drain up after {!Admission_policy.patience} looks; the
    policy and its progress argument are {!Admission_policy}'s. A
    {!blocking} wait and a load's wait for its tasks are
    {!Runtime_memory.parked}, so that the domains waiting on the drained
    pool do not keep its compaction away. OCaml 5.4 could
    corrupt the weak tables a terminating domain left behind; OCaml 5.5 fixes
    that defect, while the persistent pool also amortises domain creation. *)
val default_jobs : unit -> int
(** {!Domain_budget.cores}: a load may check as many theories at once as
    the processor runs domains in parallel. *)

val blocking : (unit -> 'a) -> 'a
(** Run a wait, such as for another load's check of a theory, that uses no
    processor, so that a worker running it is not counted against the cores
    meanwhile, nor against its load's [jobs]: the load may dispatch other
    work in its place. Elsewhere than on a worker it simply runs the wait.
    Either way the wait is {!Runtime_memory.parked}. *)

val assist : jobs:int -> control:Search_control.t -> (Search_control.t -> unit) -> unit
(** [assist ~jobs ~control work] runs [work control] on the calling domain
    and, alongside it, [work] on as many as [jobs - 1] pool workers, never
    more than the pool runs at once, each given a view of [control] that is
    cancelled once the caller's [work] has returned or raised. Helpers are
    queued before every other task of the load's class ({!demand}),
    but the caller never waits for one to start: assistance only adds to
    the caller's own work, which must itself finish everything and return
    once nothing is left, polling its control meanwhile. Helpers still
    queued then are withdrawn; those running are awaited before return. A
    helper's failure other than a control exception is raised on the
    caller after the caller's own work succeeds. With [jobs = 1] this is
    [work control]. *)

type demand
(** Whether some operation awaits the loads started under it ({!within}):
    a research request awaits each of its loads, and the editor awaits its
    check of the document in view, while its checks of the other open
    documents and of closed theories are speculative. Work in the pool's
    queue that an operation awaits precedes all speculative work, whatever
    their priorities. Within each class, the loads with work queued take
    turns, the helpers of an {!assist} ahead of every check: a load joins
    the back of the rotation when its first task is queued, and each time a
    worker takes work it takes the highest-priority task of the load at the
    front ({!run}), which goes to the back if it has more queued. One
    load's priorities are never weighed against another's. So, while a load
    has work queued, the turns take at most one task of each other load of
    its class before its own next task, however many and however urgent the
    others' tasks. But turns bound only a load's wait for its next task:
    a load with a backlog would get one task a round, and the tail of the
    backlog would wait behind every load that arrived meanwhile. So each
    check also ages. Each time a task queued after it in its class is taken
    first, it has been overtaken once, and a check overtaken as many times
    as the pool admits tasks at once ({!usage}'s [admitting]) is due: the
    oldest check due of the first class with checks queued is taken before
    any turn. No queued check is therefore overtaken by more tasks queued
    after it than the pool's [limit], whatever their loads or priorities,
    nor more than once while memory pressure admits one task at a time;
    it waits for the work queued before it and at most that many tasks
    queued after it. Awaited work keeps its precedence over speculative
    work, which no aging overrides: speculative work delays nobody, and an
    operation that comes to wait for it promotes it ({!await}) with its
    arrival and overtakings, so that its bound among the awaited holds from
    when it was queued. Helpers do not age, since a helper's wait delays
    nothing. While memory pressure admits one task at a time, helpers go
    last instead of first: the task admitted is a due check, or the front
    load's other than the helpers', and a helper's only when no other work
    is queued. Every load's discovery queues helpers, which would otherwise
    hold the one slot while new loads keep starting. A demand awaited
    stays so. *)

val awaited : unit -> demand
(** A demand awaited from the start. *)

val speculative : unit -> demand
(** A demand nobody awaits until {!await}. *)

val await : demand -> unit
(** An operation now awaits the loads of [demand]: their work already
    queued moves ahead of all speculative work, keeping each load's turn and
    the order of its tasks, so that among the awaited it is where it would
    have been had it been awaited from the start, and their later work is
    queued awaited. Does nothing to a demand already awaited. *)

val is_awaited : demand -> bool

val within : demand -> (unit -> 'a) -> 'a
(** [within demand action] runs [action] so that every load it starts on
    the calling domain has [demand]. A load takes its demand when it
    starts. A worker runs each task within the demand of the task's load,
    so that the loads and {!assist} helpers a task starts have it too.
    Loads are speculative elsewhere. *)

val current : unit -> demand
(** The demand of the loads the calling domain starts now. *)

type usage = {
  running : int;  (** Workers running work, those in a {!blocking} wait and those {!assist}ing apart. *)
  assisting : int;  (** Workers helping a caller through {!assist}, as they help a load discover its theories. *)
  blocked : int;  (** Workers whose work is in a {!blocking} wait, counted against no core. *)
  resuming : int;  (** Workers whose {!blocking} wait has ended, waiting for a core to run their work on again. *)
  queued : int;  (** Work waiting for a worker, helpers among it. *)
  awaited : int;  (** Of the work queued, that some operation awaits ({!demand}), which goes first. *)
  workers : int;
  (** Workers spawned, which live as long as the process: those running,
      {!blocked}, resuming and idle alike. *)
  limit : int;  (** The most workers that run work at once: the cores, within the domain budget. *)
  admitting : int;
  (** The most workers that may run work once another takes some now: [limit],
      one while memory is pressured ({!Runtime_memory.pressured}), or none
      while the pool drains. *)
  draining : bool;
  (** Whether the pool is draining to compact a footprint that retains a
      passed peak ({!Admission_policy}): it starts no work until the work
      under way has finished and the heap has been compacted, or the drain
      is given up. *)
  oldest_queued_seconds : float;
  (** How long the work queued longest has waited for a worker, or zero
      with none queued. *)
}

val usage : unit -> usage
(** The pool's use now, across every load. *)

val run : ready:(int -> 'a option) -> priority:(int -> int) -> independent:bool -> jobs:int -> control:Search_control.t ->
  dependencies:int list array ->
  prepare:(int -> Search_control.t -> 'a) ->
  successful:('a -> bool) -> complete:(int -> 'a -> unit) ->
  publish:(int -> 'a -> unit) -> unit
(** Dependency indices must precede their dependant in canonical order.
    Cold tasks whose dependencies have succeeded are dispatched highest
    [priority] first, and in canonical order among equals. A load has at
    most [jobs] dispatched tasks unfinished at once, those in a {!blocking}
    wait apart, and never more than {!Domain_budget.theory_workers} however
    many wait. Each task receives its own default step
    allowance; [control] supplies only cancellation and trace, never steps, so
    a task's outcome depends neither on the caller's budget nor on which other
    tasks run. Results are completed immediately and published on the
    caller, after the work they make ready has been dispatched, as they
    finish, each after its dependencies: no result waits for an unrelated
    earlier position that priority leaves until later. A failure cancels
    later positions while earlier work finishes, and is published once
    every earlier position has been, so that the failure published is the
    first canonical one. All of a load's work has finished before return or propagation of
    exceptions, and no worker retains it. When [control] is cancelled, or
    another control exception ends the load, every successful result whose
    dependencies were all published successfully is still published, in
    canonical order, before the exception propagates: what a load finished
    outlives the request that started it. A [publish] that is itself
    cancelled meanwhile ends this early.
    [prepare], [complete], [successful] and [publish] run on the caller; the
    function returned by [prepare] runs on the worker. Trace queues are bounded.
    [independent] instead confines a failure to its dependants: they are
    skipped, never prepared or published, all other work continues, and the
    failure is published as it finishes.
    [ready], asked once of a task whose dependencies have succeeded, on the
    caller, gives a result already at hand, such as a theory unchanged since
    it was checked: the task is then finished at once, never prepared, and
    takes no worker. [priority], asked once of a task whose dependencies
    have succeeded, on the caller, is its urgency within this load, such as
    the length of the longest chain of the load's theories that import it:
    higher first, and in order of arrival among equals. It orders the probing
    of [ready] as well, in small batches between publications, so that a
    load of unchanged theories holds only those its priority has reached and
    not yet published. It orders this load's dispatch and
    its tasks in the pool's queue, never those of another load, with which
    the load takes turns ({!demand}). Runtime startup failures reclaim their worker reservations. If no
    productive worker remains, queued work refuses rather than waiting for a
    worker that does not exist; another load receives a resource limit rather
    than inheriting the initiating load's cancellation or interrupt. *)

type places
(** A load's places: the [jobs] of {!run}, which its theories' checks share
    with the helpers they borrow places for ({!lend}). A task running holds
    a place, except while in a {!blocking} wait; a helper holds one from
    its start to its end; and the load dispatches a theory only into a
    place neither holds. While a theory of the load is ready to run with no
    place, no place is lent, and the helpers give theirs back as soon as
    they finish their current work: the load's theories come before the
    proofs its theories fork. *)

val places : jobs:int -> places
(** The places of a load of [jobs], never more than
    {!Domain_budget.theory_workers}. [jobs] must be positive. *)

val capacity : places -> int
(** How many places there are. *)

val lend : places -> control:Search_control.t -> helper:(wanted:(unit -> bool) -> Search_control.t -> unit) ->
  (recruit:(unit -> unit) -> 'a) -> 'a
(** [lend places ~control ~helper action] runs [action ~recruit] on the
    caller, which must be running a task of the load whose places these
    are. Each [recruit ()] queues as many helpers on pool workers as the
    load has places idle now, counting those queued and not yet started.
    A helper that starts borrows a place, or ends at once when none is
    idle, and runs [helper ~wanted view] holding it, where [view] is a view
    of [control] cancelled once [action] has returned or raised. [helper]
    must return once it has nothing to do or [wanted ()] is false, which it
    is while a theory of the load is ready with no place; its place is then
    given back. So the caller's task and its helpers never hold more of the
    load's places than there are, and never one a ready theory could have.
    Helpers still queued when [action] ends are withdrawn, and those
    running are awaited before return. A helper's failure other than a
    control exception is raised on the caller after [action] succeeds. *)

val run_with_steps : places:places -> steps:(int -> int) -> ready:(int -> 'a option) -> priority:(int -> int) ->
  independent:bool -> control:Search_control.t -> dependencies:int list array ->
  prepare:(int -> Search_control.t -> 'a) -> successful:('a -> bool) ->
  complete:(int -> 'a -> unit) -> publish:(int -> 'a -> unit) -> unit
(** As {!run}, with explicitly planned positive per-task soft search
    counters, and with [places] for its [jobs], which the load's theories
    may lend their helpers ({!lend}).
    [steps] runs on the caller immediately before each cold dispatch; ready
    results need no planning. Cancellation, accounting, shared pool
    admission and ancestor hard work budgets are unchanged. No running caller
    counter is reset or replenished. *)

module For_test : sig
  type handoff = Before_enqueue | Before_restore | Before_take | Before_run | Before_complete | After_lease | Before_finish
  val with_handoff : (handoff -> unit) -> (unit -> 'a) -> 'a
  (** Scoped internal pool fault injection, not a protocol or scheduling option.
      The callback is captured by submitted tasks and released when the load
      ends. Enqueue/restore/take checkpoints run under the queue lock and must not
      block, acquire other locks or reenter the pool. A restore/take refusal
      retries before execution; a run refusal is the owned task's failure.
      The completion checkpoint uses the load completion lock; injected
      memory/stack exhaustion there exercises delivery without queue allocation.
      After-lease may also run under the queue lock. After-lease and
      before-finish faults exercise emergency settlement; that path bypasses all hooks so a failure cannot strand detached queued work.
      Restore runs only for a worker that waited at the idle boundary; one
      that finds work queued takes it without. *)

  val resting : unit -> int
  (** The workers waiting at the idle boundary now, their nurseries shrunk:
      those that found no work for a short while. *)
end
