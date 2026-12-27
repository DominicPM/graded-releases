(** The heartbeat of a long command-line run: a line on standard error when
    nothing has been reported for a while, and a report of what the run is
    doing whenever the process receives [SIGUSR1]. [graded_cli check] and
    [graded_cli html] share it. *)

type t
(** A run's clock and the time of its last report. Safe to use from every
    domain. *)

val start : unit -> t
(** A heartbeat whose clock starts now, with a report just made. *)

val elapsed : t -> float
(** Seconds since {!start}, on the monotonic clock. *)

val reported : t -> unit
(** Record that the run has just reported progress, so that the next quiet
    report waits for another {!quiet_after} seconds. *)

val quiet_after : float
(** Seconds without a report after which a tick reports anyway: 15. *)

val memory : unit -> string
(** The process's memory now, on one line for a report: live major data as
    the latest completed major collection found it, the major heap and its
    peak, the footprint and its peak, the swap space the host is using,
    the memory budget and footprint stop in force, if one was asked for
    ({!Graded.Runtime_memory.protect_host}), and, once any has run, the
    collections that stopped every domain ({!Graded.Runtime_memory.pauses}).
    A run killed for want of memory leaves its last such line as evidence.
    Measurements the host does not report are said to be unknown. *)

val write : string -> unit
(** Write text on standard error in one system call, without the channel's
    lock, so that the heartbeat's domain may write while another holds it.
    A standard error that is closed, or a pipe whose reader has gone, takes
    nothing and raises nothing, and is replaced as
    {!Graded.Stderr_line.lost} does. *)

val watch :
  t -> ?label:string -> ?tick:float -> ?on_tick:(float -> unit) -> quiet:(float -> unit) -> request:(float -> unit) ->
  (unit -> 'a) -> 'a
(** [watch heartbeat ~quiet ~request action] runs [action] beside a
    heartbeat domain that ticks every [tick] seconds (default 5, at least
    0.2). Each tick first writes a line, beginning with [label] (default
    [graded_cli]), when memory begins to hold new work back
    ({!Graded.Runtime_memory.restraint}), saying why, when the reason
    changes, and when it no longer does, saying for how long it did. It
    then calls [on_tick] with the elapsed time and then, once
    {!quiet_after} seconds have passed since the last report, [quiet] with
    it, recording a report. [SIGUSR1] calls [request] with the elapsed time
    within a tenth of a second. Every callback runs on the heartbeat's
    domain, never in a signal handler, so that it may take locks the code
    the signal interrupted holds; the handler only records the request. The
    heartbeat's domain blocks [SIGINT], [SIGTERM] and [SIGHUP], so that the
    exception a handler of one raises, such as Ctrl-C's [Sys.Break], is
    raised in the run rather than in the heartbeat. The domain is joined and the previous [SIGUSR1] handler restored when
    [action] returns or raises. Watches do not nest: a process has one
    [SIGUSR1] handler. *)
