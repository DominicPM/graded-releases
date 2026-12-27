(** The domains one process may spawn, of the {!total} the OCaml
    runtime allows a process, divided among what spawns them so that their
    limits together stay within it. Every limit is a whole number of one
    {!share} of what remains once {!reserved} is set aside, so changing the
    total or the reserve rescales them all together. A domain that cannot be
    spawned regardless, as when another part of the process holds more than
    its allowance, is refused as a capacity error by whatever asked for it. *)

val total : int
(** The domains the OCaml runtime allows a process by default: 128. *)

val reserved : int
(** Those kept for the few domains no limit here counts: the main domain,
    the research socket's listener, a bridged agent's reader and its output
    writer, the headless authority's shutdown watchdog or the memory
    maintenance of a bridge's standalone service, and the language
    server's two check workers, one for open documents and one for closed
    theories, and a command-line run's heartbeat: 8. *)

val share : int
(** One part of the rest, of which each limit below takes whole parts: 8. *)

val cores : int
(** The domains the processor runs in parallel,
    [Domain.recommended_domain_count ()]: what bounds work bound by the
    processor, such as checking theories. A busy domain beyond them adds no
    throughput, and every domain takes part in each stop-the-world minor
    collection. [GRADED_CORES], when set, names fewer: a positive integer,
    taken at most up to the processor's count, so that processes sharing a
    machine can divide its cores between them. This divides no domains; it
    is no limit of the budget. A setting that is no positive integer is
    ignored here, and refused by {!check_environment}. *)

val check_environment : unit -> unit
(** Refuse, with {!Refusal.Refused}, the environment's current
    [GRADED_CORES] setting if it is not a positive integer. {!cores} ignores
    such a setting, so that merely linking the library never raises: a
    program's entry point calls this first, to report the setting in its own
    usage message. *)

val call_workers : int
(** The fixed pool of domains that run tool calls, shared by every
    connection of the process: two shares, so that a lone connection may
    keep every bounded operation ({!operations}, two shares) running, each on
    the call worker awaiting it. A call arriving while every worker runs one
    waits for a worker in a queue. Calls that must answer promptly whatever
    else runs are served apart ({!prompt_workers}). *)

val prompt_workers : int
(** The domains that serve the calls that must answer promptly however busy
    the call workers are, such as a job's poll, a cancellation, a release and
    the server's status: one share. Such a call never waits for one: when
    none is free it is refused at once, and the client may retry it. *)

val calls_per_connection : int
(** The tool calls one connection may have running or queued at once on the
    call workers while other connections are open: half of {!call_workers},
    so that no connection holds every worker. A lone connection may use them
    all. Calls served apart ({!prompt_workers}) are not counted. *)

val queued_calls : int
(** The tool calls that may wait for a worker at once, across every
    connection: four times {!call_workers}. They hold no domain while they
    wait; a call beyond the bound is refused, and the client may retry it. *)

val clients : int
(** The agents a language server serves at once over its research socket:
    two shares. *)

val connections : int
(** The socket's connections at once, those still in their handshake among
    them, each read on a domain of its own: three shares. *)

val operations : int
(** The bounded research operations that may run at once, each on an
    attempt domain of its own: two shares. *)

val abandoned : int
(** The abandoned attempts, which ignored their stop and still run, that a
    process tolerates before refusing further bounded operations: one share. *)

val jobs : int
(** The background jobs that may run, or wait to run, at once, each waiting
    on a domain of its own: two shares. *)

val set_minor_heap : int -> unit
(** [set_minor_heap words] gives each domain {!spawn} starts from now on a
    minor heap of [words] words. The runtime starts a new domain at the
    minor heap [OCAMLRUNPARAM] gives, or at its default, never at the one
    [Gc.set] chose for the domain spawning it; every domain takes part in
    each stop-the-world minor collection, so one small minor heap makes them
    all meet often. *)

val spawn : (unit -> 'a) -> 'a Domain.t
(** [Domain.spawn], with the minor heap {!set_minor_heap} last chose, if
    any, set first in the new domain. Startup confirms only runtime nursery
    setup and allocation-counter seeding before returning; setup failures are
    joined and raised on the caller without entering [work]. An interrupted
    creator aborts and joins an uncommitted child. Work exceptions remain the
    result of {!Domain.join}. Every owned domain is spawned through this. *)

val theory_workers : int
(** The domains that check theories, shared by every load of the process
    however many run at once: four shares. At most {!cores} of them check at
    once; the others stand in for workers that wait on another load's check
    rather than checking. A load's work beyond the workers free waits in the
    pool's queue. *)

val idle : (unit -> 'a) -> 'a
(** Wait at a worker's idle boundary without retained recomputable caches.
    The nursery is left as it is: resizing it stops every domain. Callers
    must wait here before removing owned work from their queue. *)

module For_test : sig
  type startup = Before_heap | Before_seed | Before_commit
  val with_startup : (startup -> unit) -> (unit -> 'a) -> 'a
  (** Scoped internal startup fault injection, with no protocol option or
      process-wide callback registry. Heap/seed hooks run in the child;
      commit runs in the creator. Hooks must not acquire caller locks.
      They are cleared before the child enters its potentially permanent work. *)
end
