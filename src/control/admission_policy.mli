(** When the shared theory pool ({!Theory_scheduler}) may start queued work
    while memory restrains it, and when it drains to compact the heap. The
    decision is a pure function of the readings below, so that its progress
    can be tested over every reading and sequence of readings.

    {1 The policy}

    Without restraint ({!Runtime_memory.pressured}) the pool runs as many
    tasks as it has cores. Under restraint it runs one at a time: each task
    holds what it builds until it finishes, so running fewer finishes what
    was started before more is started.

    One task at a time relieves live data, but not a footprint that
    {e retains} free space ({!Runtime_memory.retaining}): the runtime keeps
    the pools a passed peak released mapped until it compacts, and in a
    responsive process every compaction waits until no domain computes.
    With one task always running, no domain is ever idle, so the footprint
    stays where the peak left it and the restraint never lifts: the pool
    ran one check at a time for over an hour, with a footprint of 22.4 GiB
    of which 3.8 GiB was live. So when restraint meets a retaining
    footprint, with work queued and the compaction rest passed
    ({!Runtime_memory.drain_rested}), or when a caller asked for a
    compaction that could not run ({!Runtime_memory.request_drain}), the
    pool {e drains}: it admits nothing new, lets the tasks under way finish,
    and once none runs and no domain computes
    ({!Runtime_memory.computing_domains}), it compacts once, under the
    collection lock. The compaction ends the drain, whatever it returned;
    the rest it begins keeps a footprint that compaction cannot reduce from
    draining the pool again until the rest has passed. A restraint by live
    data, by the host's available memory or by a footprint that is mostly
    live data drains nothing: there one task at a time is the relief.

    A drain compacts only when no domain computes: every request is then
    either waiting for the pool's queued work, which waits for the
    compaction, or has not yet arrived. So no compaction runs while a
    request is being answered. If some domain computes throughout
    {!patience} looks with nothing under way in the pool, the drain is given
    up ([Give_up]): the pool admits one task again, and the abandonment
    begins the same rest as a compaction.

    {1 Progress}

    Whenever work is queued, within a bounded number of scheduling decisions
    either a queued task starts or the heap is compacted. No rule here
    waits for a state that another rule here prevents:

    - {e Open} admits at least one task ([admitting >= 1]). A queued task
      waits only for tasks under way to finish, never for a reading to
      change.
    - {e Draining} admits none, but each of its conditions to end is
      reached without admitting anything. Tasks under way finish without
      new admission: a task that waits for queued work waits in a
      {!Theory_scheduler.blocking} wait, which counts it out of [running],
      and assistance never waits for a helper to start. A task resuming
      from such a wait resumes within the cores, not within [admitting].
      Once nothing runs or resumes, each look ({!decide} with [~poll:true})
      either compacts, which ends the drain through [compactions], or
      counts towards {!patience}, after which the drain ends regardless.
      The release of a drain thus never depends on admission, which the
      drain withholds, nor on a domain ceasing to compute, which the drain
      cannot force.
    - Draining depends on looks. The pool's workers held back by admission
      look four times a second while work is queued and no worker resumes
      ({!Theory_scheduler.usage}); a worker whose task finishes looks for
      the next at once. A worker is free to look whenever nothing runs, so
      a drain whose tasks have finished is looked at.
    - A compaction ({!Runtime_memory.reclaim} or the drain's) or an
      abandoned drain begins a rest, during which only a request starts
      another drain, so drains alternate with admission rather than repeat.

    The rules of {!Runtime_memory} that wait for no domain to compute
    ({!Runtime_memory.serve_responsively}) are satisfied by the drain's
    state rather than hoped for: once the pool has drained, the domains
    still inside {!Runtime_memory.working} are those waiting for its queued
    work, which wait {!Runtime_memory.parked}: request domains awaiting
    their operation or their load, load coordinators awaiting their tasks,
    tasks blocked on other loads' checks and job polls.

    {1 Every rule that withholds work, and what releases it}

    Each rule below waits only for work that does not wait for it, so the
    rules form no cycle; the theory pool is the one they all end at, and
    its progress is argued above.

    - {e Runtime_memory's relief} ({!Runtime_memory.reclaim},
      {!Runtime_memory.settle}, {!Runtime_memory.compact}) withholds a
      stop of the world while a domain computes. It is released by the
      domains' work ending, or parking to wait for other work; it withholds
      no work itself. A drain asked for ({!Runtime_memory.request_drain})
      is released at the first relief or drained look that finds no domain
      computing, or when the drain is given up.
    - {e Restraint} ({!Runtime_memory.pressured}) withholds all but one
      task. It is released when live data falls, which the task running
      and natural collections achieve; when the host frees memory, which
      is outside this process; or, for a retaining footprint, by the drain
      above. It never admits zero tasks except within a drain, which ends
      as argued.
    - {e The pool's queue} ({!Theory_scheduler}): a worker held back looks
      while work is queued and nothing resumes. A task resuming from a
      blocking wait waits for fewer than [limit] tasks running, which
      tasks finishing achieve; while one resumes no queued task starts, so
      resumption cannot be overtaken without end. A blocking wait itself
      awaits a check another load leads, which is running, since a flight
      is led from within its running check, or an image encoder slot,
      which a running encoder frees.
    - {e Image encoders} (one while restrained) wait for an encoder to
      finish and the writer to bring the byte queue below its bound; the
      writer and the encoders wait for nothing the pool withholds.
    - {e Research admission} admits an operation while fewer than the
      capacity run, counting abandoned ones, and always while none runs,
      and while its steps fit beside those running. It is released by
      running operations ending, at their limits at the latest, or, for
      abandoned ones, when their own work ends; that work waits at most on
      the theory pool. A capacity refusal is an answer, not a wait.
    - {e The commit lock} is held by one application while it rechecks
      importers through the theory pool; waiters poll, parked. The pool
      never waits for the lock. *)

type phase =
  | Open  (** Admitting by restraint alone. *)
  | Draining of {
      compactions : int;  (** The runtime's compactions as the drain began. *)
      looks : int;  (** Looks since nothing ran or resumed, towards {!patience}. *)
    }

type readings = {
  restrained : bool;  (** {!Runtime_memory.pressured}. *)
  retaining : bool;  (** {!Runtime_memory.retaining}. *)
  rested : bool;  (** {!Runtime_memory.drain_rested}. *)
  requested : bool;  (** {!Runtime_memory.drain_requested}. *)
  compactions : int;  (** {!Runtime_memory.compactions}. *)
  running : int;  (** Tasks running, those in a blocking wait apart. *)
  resuming : int;  (** Tasks whose blocking wait has ended, waiting for a core. *)
  queued : int;  (** Tasks waiting to start. *)
  computing : int;  (** {!Runtime_memory.computing_domains}, the looking worker apart. *)
  limit : int;  (** The cores the pool runs tasks on, at least one. *)
}

type action =
  | Wait  (** Nothing beyond admission. *)
  | Compact  (** Compact the heap now, outside the pool's lock ({!Runtime_memory.compact_drained}). *)
  | Give_up  (** The drain is abandoned: begin its rest ({!Runtime_memory.abandon_drain}). *)

type decision = {
  phase : phase;  (** The phase from now on. *)
  admitting : int;  (** The most tasks that may run once another starts. *)
  action : action;
}

val patience : int
(** The looks a drain waits, once nothing runs or resumes in the pool, for
    no domain to compute: forty, ten seconds at four looks a second, as long
    as a few editor requests or proof experiments take. *)

val decide : phase -> readings -> poll:bool -> decision
(** The decision of the pool in [phase] with [readings]. With [~poll:false]
    it only enters or leaves a drain and never returns an action, so that
    it may be read whenever a worker asks how many tasks may run; with
    [~poll:true], a worker's look, it may also count towards {!patience},
    compact or give up. A drain ends when the queue empties, when its cause
    recedes (neither a request nor restraint with a retaining footprint),
    when the runtime has compacted since it began, or by [Give_up]. *)
