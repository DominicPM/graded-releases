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
    than a fifth of its memory available; none refuses it.

    A batch command that must not exhaust its host calls {!protect_host}:
    under a budget asked for, it then also stops once its footprint reaches
    a limit derived from the budget that a compaction does not bring it
    back below. No budget is ever derived from physical memory: checking
    the library takes what it needs unless a budget is asked for.

    A server whose requests must be answered promptly calls
    {!serve_responsively}: collections that stop every domain then wait
    until no work is under way. *)

(** Where the budget came from: asked for, by [--memory-limit] or
    [GRADED_MEMORY_LIMIT_MB]; or none. *)
type budget_source = Explicit | Disabled

type usage = { heap_bytes : int; live_bytes : int; estimated_live_bytes : int; limit_bytes : int option;
               budget_source : budget_source;
               footprint_bytes : int option;  (** The host's process footprint, sampled at most every 250 ms. *)
               footprint_stop_bytes : int option;
               (** The footprint at which {!exhaustion} stops work, when {!protect_host} set one. *)
               physical_bytes : int option;  (** Installed physical memory, when the host reports it. *)
               available_bytes : int option;
               (** The memory the whole host has available, sampled at most every 250 ms, when it reports it. *)
               major_collections : int; minor_collections : int }

val configure : mebibytes:int -> unit
(** Set an explicit estimated occupied-major-heap budget in MiB. Zero removes
    it; negative values are invalid. No budget is installed until a caller
    configures one. It removes a footprint stop {!protect_host} set.
    Retained payload and concurrency limits are independent. *)

val protect_host : unit -> unit
(** For a batch command, such as a check or a publication, whose growth
    would otherwise page the whole host. While a budget asked for is in
    force and the host reports its memory, {!exhaustion} also stops work
    once the footprint reaches twice the budget or 80% of physical memory,
    whichever is less, and a compaction finished since it got there has
    not brought it back below: the first poll to find it there compacts
    the heap, unless another caller owns collection. Without a budget it
    stops nothing. Call it after {!install_host} and any {!configure}. *)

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

val admits : int -> bool
(** [admits bytes]: whether live data could grow by [bytes] and stay short of
    holding work back, both near a budget asked for (three quarters of it)
    and near exhausting the host ({!live_dangerous}). Live data is the
    estimate, or a fresh collection's sample where the estimate alone would
    refuse. A load estimates what it will hold before it starts checking
    and asks this. *)

val live_confirmed_dangerous : unit -> bool
(** Whether live data is dangerous ({!live_dangerous}) by the sample of a
    fresh full collection, not by the allocation estimate alone. *)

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
(** Whether occupied major data has reached a configured budget, or the
    footprint the stop {!protect_host} set. Crossing the allocation estimate requests a full
    GC before refusal: discarded temporary allocations are not live proof
    data. Collections are shared and throttled as for {!confirmed_pressure}.
    A poll never waits for another collector. This cooperative policy can
    overshoot between confirmations; it is not an operating-system
    allocation limit. Recovery scopes bypass it. *)

(** What {!exhaustion} found: live major data beyond its budget, or a
    footprint beyond the stop {!protect_host} set, after a compaction. *)
type exhaustion =
  | Live_data of { live_bytes : int; budget_bytes : int }
  | Footprint of { footprint_bytes : int; stop_bytes : int }

val exhaustion : unit -> exhaustion option
(** As {!exhausted}, saying the numbers reached; live data is judged
    before the footprint. *)

val describe_exhaustion : exhaustion -> string
(** The live data or footprint reached and its limit, in MiB, for a
    diagnostic. *)

val with_recovery : (unit -> 'a) -> 'a
(** On this domain only, permit administrative status, release, cancellation,
    polling and collection even above the budget. This bypasses only
    [exhausted], preserving request deadlines, steps and cancellation; never
    use it for proof execution, source publication or new job admission. *)

val retaining : unit -> bool
(** Whether the footprint, when the host reports it, has reached three
    times the live data the latest major cycle found and 512 MiB more: the
    free space of a peak that has passed, in pools that collections
    released or that a few survivors keep, which the runtime keeps mapped,
    and its heap statistics leave out, until a compaction returns it. A
    working heap stays within about two and a half times that sample. *)

val reclaim : unit -> unit
(** Under pressure, relieve it without waiting for another caller's
    collection lock. While the footprint is pressured, lower the runtime's
    space overhead to 40 and compact the heap at most once a minute, and
    less often if compacting takes over a twentieth of that time,
    returning released pools to the operating system: the rest is measured
    from its own last compaction, whatever {!compact} did since; once it is not,
    restore the space overhead it replaced. If the host reports spare memory,
    skip automatic compaction when the last live heap alone already exceeded
    the 85% footprint backstop. Whatever the host's share, a footprint
    {!retaining} the free space of a passed peak is compacted with the same
    rest, so that the footprint returns near the heap in use soon after the
    work that needed the peak, busy or not. A drain asked for
    ({!request_drain}) compacts at the first relief that finds no domain
    computing, whatever the pause. Under a budget's live-data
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
    caches first. In a responsive process ({!serve_responsively}) none of
    these collections runs while a domain works. *)

val compact : reason:string -> bool
(** Compact the heap now, publish its live sample to the guard and resample
    the footprint; [reason] names the caller in its pause record
    ({!Requested}). Explicit collection requests use this; in a responsive
    process ({!serve_responsively}) it compacts only while no other domain
    computes, and otherwise returns [false], when the caller may
    {!request_drain} instead. It leaves
    {!reclaim}'s rest between automatic compactions as it was: a compaction
    asked for is the caller's choice, and must not hold automatic relief
    back for twenty times its own duration. Returns [false]
    immediately when another caller owns collection, otherwise [true] after
    compaction. It never waits for another collector's lock. *)

val stopped_seconds : unit -> float
(** The seconds this process has spent so far in the full collections and
    compactions this module ran, for {!reclaim}, {!compact} or a
    confirmation of pressure. Each stops every domain until it ends, so
    that work on any domain stands still meanwhile. *)

type timer
(** A started measurement of the time some work had. *)

val start_timer : ?clock:(unit -> float) -> unit -> timer
(** Start measuring now, on [clock], in seconds, by default the wall
    clock. *)

val working_seconds : timer -> float
(** The seconds [clock] advanced since the timer started, less those the
    process spent stopped meanwhile ({!stopped_seconds}), and never less
    than zero: what the measured work took, which a collection started on
    another domain, or by a poll of the guard within it, does not inflate.
    A declaration's timing uses it, so that a compaction of a large heap,
    which takes seconds, is not reported as a slow declaration. *)

(** {1 Collections that stop the world}

    A full collection or a compaction this module starts stops every domain
    until it ends: each domain helps it, and none runs its own work
    meanwhile, an editor's request loop included. Each is timed, with what
    started it, so that a pause that held up work can be told from slow
    work. *)

(** What started a collection: confirming that live data has reached a
    budget, or three quarters of it, for {!exhausted} or
    {!confirmed_pressure}; {!reclaim} relieving a budget's pressure,
    confirming live data near the host's limit, compacting a pressured
    footprint or one {!retaining} a passed peak; a drained theory
    pool or a drain asked for ({!compact_drained}, {!request_drain}); a
    footprint at the stop {!protect_host} set; or a caller's own request to
    {!compact}, naming itself. *)
type cause =
  | Exhaustion_confirmation
  | Budget_relief
  | Host_live_confirmation
  | Footprint_relief
  | Retained_peak
  | Drained
  | Footprint_stop
  | Requested of string

type pause = {
  compaction : bool;  (** A compaction, rather than a full collection. *)
  cause : cause;
  seconds : float;
  heap_bytes : int;  (** The major heap as the collection began. *)
  live_bytes : int;  (** The live data it left. *)
  working : int;  (** The domains doing work ({!working}) as it began, its own among them. *)
}

val long_pause_seconds : float
(** A pause at least this long, 1 s, is reported to {!on_long_pause}'s
    reporter: long enough to hold up an editor's answer noticeably. *)

type pauses = { count : int; longest : pause option; latest : pause option }

val pauses : unit -> pauses
(** The collections this module has started since the process began, the
    longest and the latest; {!stopped_seconds} is what they took in all. *)

val on_long_pause : (pause -> unit) -> unit
(** Report every pause of at least {!long_pause_seconds} from now on by
    calling the function given, on the domain that collected, once the
    collection has ended. It replaces any reporter given before; an
    exception it raises, other than a control one, is ignored. *)

val describe_pause : pause -> string
(** What a pause was, what started it, how long it took and over what
    heap, as a clause for a log line. *)

val working : (unit -> 'a) -> 'a
(** [working action] runs [action] counted as work that a collection
    stopping the world would hold up, such as a theory check, a proof
    replay, a research call or an editor request; a domain already working
    is counted once. It computes ({!computing_domains}) except while
    {!parked}. *)

val parked : (unit -> 'a) -> 'a
(** [parked wait] runs [wait], a wait for work elsewhere that uses no
    processor, such as a request awaiting its operation or its load, a load
    coordinator awaiting its tasks, a task awaiting another load's check or
    a job poll, so that a working domain does not count as computing
    meanwhile. Rules that wait for no domain to compute
    ({!serve_responsively}) are then reached once the work it waits for
    has stopped, as a drained theory pool's has ({!Admission_policy}),
    rather than never, since such a domain waits for that very work.
    [wait] must not compute: a domain parked is not counted, however deeply
    it then nests {!working}. Outside {!working} it simply runs [wait]. *)

val working_domains : unit -> int
(** The domains running inside {!working} now. *)

val computing_domains : unit -> int
(** The domains running inside {!working} and not {!parked} now. *)

val quiet_seconds : unit -> float
(** How long no domain has computed, in seconds: zero while one does. *)

val serve_responsively : unit -> unit
(** Make this process a server whose requests must be answered promptly,
    as the editor's language server and a research server are. From then
    on nothing here stops the world while work is under way, except a
    footprint at the stop an explicit budget set ({!exhaustion}), which
    would otherwise stop all work:

    - {!reclaim}'s compactions and full collections, and {!settle}, run
      only while no domain computes ({!computing_domains}), the caller's
      own included, and either the pause, predicted from the heap and how
      long the latest of its kind took per byte, is under a second, or no
      domain has computed for five minutes;
    - a full collection confirming live data for {!exhausted} or
      {!confirmed_pressure}, and an explicit {!compact}, run only while no
      other domain computes. Otherwise the guard judges by the latest
      confirmation, as when another caller owns collection: it refuses
      only what a confirmation, and every natural cycle since, found
      beyond the threshold;
    - a compaction for a drain ({!compact_drained}, {!request_drain}) runs
      whatever its pause, but only while no domain computes: no request is
      then being answered, each waiting for the work the drain holds back
      or not yet arrived. A request arriving during the pause waits for
      it, as it would for any.

    A domain {!parked} is not computing: it waits for work that a pause
    holds up no more than it holds up that work, and counting it would let
    a request awaiting queued checks keep away the compaction the checks
    wait for.

    A batch command, which nothing waits on, keeps collecting whenever the
    guard asks. *)

val settle : reason:string -> bool
(** Compact the heap now if relief may stop the world, as
    {!serve_responsively} says, naming [reason] in its pause record:
    always in a batch command. Returns whether it compacted; it never
    waits for another collector. For maintenance that returns the free
    space of finished work. *)

(** {1 Drains of the theory pool}

    Under restraint the theory pool runs one task at a time, so in a
    responsive process no domain is ever idle for a compaction to run, and a
    footprint {!retaining} a passed peak would hold the restraint for good.
    The pool then drains, by {!Admission_policy}: it admits nothing, lets
    the tasks under way finish, and calls {!compact_drained}. These are its
    readings and actions. *)

val drain_rested : unit -> bool
(** Whether {!reclaim}'s rest has passed since the later of its last
    automatic compaction, a drain's among them, and the last drain given up
    ({!abandon_drain}): a footprint that a compaction could not reduce
    drains the pool at most once per rest. *)

val compactions : unit -> int
(** The compactions this module has run since the process began, of every
    cause: a drain ends once one has run since it began. *)

val request_drain : unit -> unit
(** Ask for a compaction at the first moment no domain computes: the theory
    pool drains for it once it has work queued, and {!reclaim} compacts for
    it whenever it finds no domain computing. For an explicit request whose
    {!compact} could not run beside other work. Any compaction, and a drain
    given up, satisfies it. *)

val drain_requested : unit -> bool
(** Whether a drain asked for has yet to be satisfied. *)

val compact_drained : unit -> bool
(** Compact the heap now if no domain computes and no other caller owns
    collection, whatever the pause, and return whether it compacted. The
    compaction counts as automatic: it begins {!reclaim}'s rest. Only a
    drained theory pool calls it, from a worker outside every task. *)

val abandon_drain : unit -> unit
(** Give up a drain that found some domain computing throughout its
    patience: begin the rest {!drain_rested} reads, and drop a request. *)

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

module For_test : sig
  val serve_in_batch : unit -> unit
  (** Undo {!serve_responsively}. *)

  val forget_compactions : unit -> unit
  (** Forget when {!reclaim} last compacted and how long it took, and any
      drain given up or asked for, and how long stops of the world took
      per byte, so that a test's relief is not held back by the rest an
      earlier test's compaction began. *)

  val predict_long_pauses : unit -> unit
  (** Predict every stop of the world to take far beyond a second, as a
      large heap's does, until a collection measures one: a responsive
      process's relief then waits for a quiet spell, as it does for a
      large heap. *)
end
