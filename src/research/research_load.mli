(** The compact account of the server's load that every research tool
    result and refusal carries as [load], so that a client can pace itself:
    how hard pressed the server is, the numbers that say so, and, unless it
    is lightly loaded, short advice drawn from that state. *)

(** The pressure ranks the domains busy, {!busy}, against the cores, beside
    the queue for operation places. *)
type pressure =
  | Low  (** Fewer domains are busy than half the cores, and nothing waits or has been abandoned. *)
  | Moderate
      (** At least half as many domains are busy as there are cores, an
          operation waits for another load's check of a theory or for the
          theory lock, an abandoned operation still runs, or the process's
          footprint has reached 45% of the host's memory, whether or not a
          memory budget was asked for. *)
  | High
      (** At least as many domains are busy as there are cores, every
          operation place is in use, by running or abandoned operations, an
          operation waits for one, every core is checking theories and
          more checks wait, checks wait while memory is pressured (live data
          near the budget, or the footprint near exhausting the host) and the pool starts none beside the one running, or checks
          wait while cores are free because every theory worker is taken,
          running or holding a check that waits for another check or for
          its image to be written, or the footprint, or the footprint live
          data implies, has reached 70% of the host's memory. *)
  | Saturated
      (** At least twice as many domains are busy as there are cores;
          operations wait for a place and a new one would wait about the
          default limit of a call, {!Research_budget.default_seconds}, or
          more, or as many wait as there are places; or so many abandoned
          operations still run that the server refuses new ones. A call
          whose wait and typical run would exceed its own limit is refused
          as [capacity.saturated]. *)

type t = {
  operations : Research_scheduler.load;  (** The research operations, as the connection sees them. *)
  theories : Graded.Theory_scheduler.usage;  (** The pool checking theories, across every load of the process. *)
}

val busy : t -> int
(** The domains busy now, all contending for the cores: the operations
    running, whose own proof search runs on their domains, the abandoned
    operations still running, and the theory workers checking theories or
    helping a load discover them. *)

val pressure : t -> pressure

val advice : t -> string list
(** Short sentences saying what the state means for the client's next
    calls, each drawn from a condition that holds now: operations queued,
    the wait a new one faces, the footprint's share of the host's memory,
    the connection at its share, cores all
    checking, checks held back by memory pressure or by a drain to compact the heap, theory
    workers all taken while cores are free, waits for other loads' checks,
    abandoned operations, and the domains busy for the cores. None when the pressure is {!Low}. *)

val to_json : t -> Graded_wire.Json.t
(** [{pressure, activeOperations, operationCapacity, queuedOperations,
    connectionCapacity, theoriesChecking, theoriesDiscovering, theoriesQueued,
    theoriesDraining, cores, waitingOperations, abandonedOperations, busyDomains,
    estimatedWaitSeconds, advice?}], [pressure] one of [low], [moderate],
    [high] and [saturated], [theoriesChecking] the theory workers checking
    theories, [theoriesDiscovering] those helping a load discover the
    theories it imports, [theoriesDraining] whether the theory pool is draining to compact the heap
    ({!Graded.Theory_scheduler.usage}), [cores] the most theory workers running at once, [waitingOperations] the waits
    of running operations for other loads' checks or the theory lock,
    [busyDomains] the domains {!busy},
    [estimatedWaitSeconds] what a new operation would wait for a place,
    and [advice] present only when the pressure is not [low]. *)

val output_schema : string * Graded_wire.Json.t
(** The [load] member of a tool's output schema. *)
