(** Process-wide allocation pressure, shared by editor and research work.
    This is a cooperative guard; it cannot stop uncooperative native code or
    replace operating-system process limits.

    No work is refused for its memory use unless a budget has been asked
    for. With one, estimated occupied major data is compared with it: three
    quarters of it is pressure and the full budget is exhaustion, each
    confirmed by a full collection. Whether or not there is a budget, a
    process footprint of 45% of physical memory, when the host reports it,
    is pressure that {!reclaim} relieves without restraining work. Live
    data whose implied footprint, with the free space the runtime keeps
    beside it, reaches 70% of physical memory, as a full collection
    confirms it, restrains work that holds memory until it finishes
    ({!pressured}), and so does a footprint of 85%, or a host with less
    than a fifth of its memory available; none refuses it. *)

(** Whether a budget was asked for, by [--memory-limit] or
    [GRADED_MEMORY_LIMIT_MB]. *)
type budget_source = Explicit | Disabled

type usage = { heap_bytes : int; live_bytes : int; estimated_live_bytes : int; limit_bytes : int option;
               budget_source : budget_source;
               footprint_bytes : int option;  (** The host's process footprint, sampled at most every 250 ms. *)
               physical_bytes : int option;  (** Installed physical memory, when the host reports it. *)
               available_bytes : int option;
               (** The memory the whole host has available, sampled at most every 250 ms, when it reports it. *)
               major_collections : int; minor_collections : int }

val configure : mebibytes:int -> unit
(** Set an explicit estimated occupied-major-heap budget in MiB. Zero removes
    it; negative values are invalid. No budget is installed until a caller
    configures one. Retained payload and concurrency limits are independent. *)

val install_host : physical_bytes:int -> footprint:(unit -> int) -> available:(unit -> int) -> unit
(** Supply the operating system's measurements: installed physical memory,
    a function returning this process's current footprint in bytes, and
    one returning the memory the whole host has available, each zero when
    it is unavailable. A nonpositive [physical_bytes] is unknown and
    removes the host's pressure. [footprint] and [available] must be cheap,
    must not allocate much, and are each called on polling paths at most
    every 250 ms; installation discards the cached samples. *)

val usage : unit -> usage
(** Constant-time runtime counters, without forcing a collection. Capacity
    [heap_bytes] includes reusable free space and is not admission pressure.
    [estimated_live_bytes] adds observed unsampled per-domain major allocation
    deltas to the live sample after the latest completed major collection.
    Owned domains seed their raw allocation counter before running work;
    their first poll of a new collection epoch reseeds to avoid counting
    precollection garbage and retired-domain counter transfers again.
    Allocation around that boundary can remain unseen until another runtime
    collection sample; allocation between polls can overshoot the budget;
    this is cooperative, and minor heaps and native allocations are outside
    this allowance, though not outside the footprint. Reading usage never
    forces a collection; {!exhausted} may request confirmation when a budget
    is crossed. *)

val pressured : unit -> bool
(** Whether estimated occupied major data has reached three quarters of a
    configured budget, live data implies a footprint of 70% of physical
    memory ({!live_dangerous}), the footprint has reached 85% of it, or
    the host reports less than 20% of it available: cheap to poll, and
    what work that holds memory until it finishes, such as theory checks,
    is restrained by. A footprint below 85% is not this pressure while the
    host has memory to spare ({!footprint_pressured},
    {!footprint_dangerous}): beyond live data it is free space the runtime
    keeps mapped until it compacts, which running less work returns none
    of, and new work reuses before the footprint grows.

    What keeps the host from paging is the available memory: whoever holds
    the rest, the server, other servers, agents or builds, no new work
    that holds memory starts beside work under way while less than a fifth
    of the host is available, so the server's footprint stops growing
    there. Compaction cannot bound it alone: {!reclaim} compacts at most a
    twentieth of the time, and a compaction of a heap of 9 GiB on a busy
    host takes 45 to 160 s, so it rests 15 to 53 minutes, while checking on
    every core grows the footprint by a third of a 24 GB host in 3 to 6
    minutes. The 85% backstop applies where the host reports no available
    memory. *)

val live_dangerous : unit -> bool
(** Whether live major data, enlarged by the runtime's current
    [space_overhead] percent of free space that a footprint keeps beside
    it, has reached 70% of physical memory, when the host reports it: near
    enough to exhausting the host that work holding memory starts one at a
    time until it recedes. With the usual overhead of 60 that is live data
    of about 44% of physical memory.

    Live data is judged first by the estimate, which is never less than
    it, and an estimate beyond the threshold by the live data the latest
    full collection confirmed, for a rest after it of twenty times the
    collection's duration and at least a minute. Without such a
    confirmation the estimate itself is judged until {!reclaim} confirms
    it. The estimate cannot be judged alone for long: the occupancy a major
    collection samples includes the garbage it has not swept, up to the
    space overhead itself, so the estimate soon implies the overhead twice
    over and would hold work back from garbage alone. *)

(** Why {!pressured} holds work back: estimated live data near a budget;
    live data implying a footprint beyond 70% of physical memory, as a full
    collection confirmed it or, before one could, as estimated; a
    footprint beyond 85% of it; or less than 20% of it available to the
    host. *)
type restraint =
  | Near_budget of { estimated_bytes : int; budget_bytes : int }
  | Host_live of { live_bytes : int; confirmed : bool; implied_percent : int }
  | Host_footprint of { footprint_bytes : int; physical_bytes : int }
  | Host_available of { available_bytes : int; physical_bytes : int }

val restraint : unit -> restraint option
(** What holds work back now, exactly when {!pressured} does. *)

val describe_restraint : restraint -> string
(** The quantities a restraint reached and its threshold, as a clause for a
    load report. *)

val footprint_dangerous : unit -> bool
(** Whether the footprint has reached 70% of physical memory, when the host
    reports both. It restrains nothing below the 85% backstop: beyond live
    data it is free space that {!reclaim}'s compactions return, each
    stopping the world for about two seconds per GiB of live data, and so
    no more than a twentieth of the time. *)

val host_short : unit -> bool
(** Whether the host reports less than 20% of its physical memory
    available, whoever holds the rest. *)

val footprint_pressured : unit -> bool
(** Whether the footprint has reached 45% of physical memory, when the host
    reports both. A footprint includes free space the runtime keeps mapped,
    but so much of it is reason to drop disposable state whether or not a
    budget was asked for. *)

val confirmed_pressure : unit -> bool
(** Whether a recent full collection confirms that live major data has
    reached three quarters of a configured budget. New research admission and its availability telemetry use
    this rather than {!pressured}: an allocation estimate includes garbage
    and cannot alone establish a refusal.
    Confirmation shares {!exhausted}'s nonblocking collector and throttle,
    which allows one forced collection every 5 s, or every 2 s per GiB of
    the live data it last found when that is longer. A confirmation above the
    threshold keeps refusing until a later completed collection samples live
    data below it. Busy or stale confirmation below the threshold defers
    refusal; this cooperative policy can overshoot between samples.
    Status-only polling can request confirmation without starting proof work.
    Recovery scopes do not hide genuine pressure in availability telemetry. *)

val exhausted : unit -> bool
(** Whether occupied major data has reached a configured budget. Crossing the allocation estimate requests a full
    GC before refusal: discarded temporary allocations are not live proof
    data. Collections are shared and throttled as for {!confirmed_pressure}.
    A poll never waits for another collector. This cooperative policy can
    overshoot between confirmations; it is not an operating-system
    allocation limit. Recovery scopes bypass it. *)

(** What {!exhaustion} found: live major data beyond its budget. *)
type exhaustion = Live_data of { live_bytes : int; budget_bytes : int }

val exhaustion : unit -> exhaustion option
(** As {!exhausted}, saying the numbers reached. *)

val describe_exhaustion : exhaustion -> string
(** The live data reached and its budget, in MiB, for a diagnostic. *)

val with_recovery : (unit -> 'a) -> 'a
(** On this domain only, permit administrative status, release, cancellation,
    polling and collection even above the budget. This bypasses only
    [exhausted], preserving request deadlines, steps and cancellation; never
    use it for proof execution, source publication or new job admission. *)

val reclaim : unit -> unit
(** Under pressure, relieve it without waiting for another caller's
    collection lock. While the footprint is pressured, lower the runtime's
    space overhead to 40 and compact the heap at most once a minute, and
    less often if compacting takes over a twentieth of that time,
    returning released pools to the operating system: the rest is measured
    from its own last compaction, whatever {!compact} did since; once it is not,
    restore the space overhead it replaced. If the host reports spare memory,
    skip automatic compaction when the last live heap alone already exceeded
    the 85% footprint backstop. Under a budget's live-data
    pressure, request a throttled full collection; footprint pressure alone
    forces none.

    An estimate that holds work back for the host's sake
    ({!live_dangerous}) and that no fresh collection has confirmed is
    confirmed by a full collection, and nothing else: no cache is trimmed.
    The rest after it, twenty times its duration and at least a minute,
    rate-limits these collections to a twentieth of the time. Measured on
    one domain, a full collection of pointer-rich live data took 1.3 to
    2.7 s per GiB while the host had memory to spare, 5.3 s for 2 GiB, and
    9 to 10 s per GiB while the host was swapping, since it reads every
    live page. A heap of 9 GiB thus takes 12 to 24 s, and then rests 4 to
    8 minutes; on a swapping host, over a minute, resting proportionately
    longer.

    The throttles reset if the wall clock moves backwards. The same
    confirmed live-data sample is shared with {!exhausted}; exceptions
    propagate after releasing collection ownership. Callers trim their own
    caches first. *)

val compact : unit -> bool
(** Compact the heap now, publish its live sample to the guard and resample
    the footprint. Explicit collection requests use this. It leaves
    {!reclaim}'s rest between automatic compactions as it was: a compaction
    asked for is the caller's choice, and must not hold automatic relief
    back for twenty times its own duration. Returns [false]
    immediately when another caller owns collection, otherwise [true] after
    compaction. It never waits for another collector's lock. *)

val register_relief : 'a -> ('a -> unit) -> unit
(** [register_relief owner relieve] lets {!relieve} call [relieve owner] to
    drop the disposable state [owner] holds, such as a cache of checked
    theories that can be loaded again. The registration holds [owner]
    weakly, and ends when it is collected. *)

val relieve : unit -> unit
(** Under confirmed live-data pressure or footprint pressure
    ({!confirmed_pressure}, {!footprint_pressured}), ask each registered
    owner to drop its disposable state, at most once a second. Pressure
    that retained caches cause is not relieved by running fewer tasks, so
    a scheduler that holds work back for memory calls this first. *)
