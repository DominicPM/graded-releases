(** The pools of domains that run tool calls, shared by every connection of
    the process, and the calls queued for them. A worker is spawned when a
    call finds none free, up to the budget, and never ends, so that a call
    pays neither for creating a domain nor for setting its minor heap, which
    stops every domain for a collection. A call that finds every worker busy
    waits in the queue, in the order calls arrived, up to
    {!Graded.Domain_budget.queued_calls} of them. The prompt workers are a
    second such pool, without a queue. *)

type handoff = Register_call | Enqueue_task | Take_task | Run_task
(** Constructor-only fault-injection checkpoints immediately before queue or
    call ownership changes. They are not protocol options. *)

type task
(** One call's place in a pool: what runs it, what ends it if it is refused
    or abandoned, and what it holds of the allowance for queued calls. *)

val byte_limit : int
(** The most a pool's queued calls may hold of the request bytes they were
    read from and the memory they retain, each counted separately. *)

val create_task :
  before_handoff:(handoff -> unit) -> fail:(exn -> unit) -> finish:(unit -> unit) -> interrupt:(unit -> unit) ->
  bytes:int -> resident_bytes:int -> ((unit -> unit) -> unit) -> task
(** [create_task ~before_handoff ~fail ~finish ~interrupt ~bytes ~resident_bytes run]
    is a call that holds [bytes] of its request's wire size and
    [resident_bytes] of memory while queued. [run release] runs it on a worker
    and calls [release] when the worker may take another call, before it
    reports its response. [fail] reports an exception the worker could not
    confine, [finish] runs when the call ends however it ends, and [interrupt]
    is called for a [Sys.Break] the call raised. [before_handoff] sees each
    ownership change. *)

type submission =
  | Accepted  (** A worker runs the call, or the queue holds it for the next free one. *)
  | Full  (** Every worker is busy and the queue holds all it may. *)
  | No_workers  (** No worker is free and none can be spawned. *)

module type POOL = sig
  val submit : task -> submission
  (** Give the call to a free worker, spawn one for it, or queue it. *)

  val withdraw : task -> bool
  (** Take a call still queued out of the queue; [false] when a worker has
      taken it already. *)
end

module Workers : POOL
(** The call workers, whose calls queue when all are busy. *)

module Prompt : POOL
(** The calls that must answer promptly run apart from those the call workers
    run and queue for: a poll waiting for a job, a cancellation or a release
    must not wait behind the very work it watches or stops. None waits for a
    prompt worker. *)
