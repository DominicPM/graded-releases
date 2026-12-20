(** A persistent, isolated proof-method worker. Failed invocations roll back
    every service request. Ordinary method failure preserves private worker
    state for tactic alternatives; protocol failures and invalid proof results
    terminate the worker, and a later check starts a new one. *)
type t

exception Error of string
(** The worker broke its protocol or returned an invalid result, or a kernel
    request it made was refused; the message is a fragment for the author.
    The worker is closed.

    A worker that cannot be started or reached, exits, or misses its deadline
    raises {!Worker_process.Error} instead, and cancellation raises
    {!Worker_process.Cancelled}. Every failure other than {!Method_failed},
    including those, closes the worker. *)

exception Method_failed of string
(** The proof method itself failed, with its message and the worker's recent
    output. The worker remains usable. *)

val start : ?cancelled:(unit -> bool) ->
  ?quotations:(int -> (Graded.Kernel_request.reference list, string) result) -> deadline:Deadline.t ->
  service:Graded.Kernel_service.t -> program:string -> arguments:string list -> unit -> t

val close : ?grace:float -> t -> unit
(** Ask the worker to stop, allowing it [grace] seconds (default half a
    second, finite and non-negative) to exit before it is killed. *)

val status : t -> Unix.process_status option
(** The worker's exit status once {!close} has reaped it. *)

val methods : t -> Graded.Ident.t list
(** The proof methods the worker has registered so far, in its order. *)

val log : t -> string
(** The worker's diagnostic output (its standard error) retained so far, with
    a note when earlier output was discarded. *)

val prove : ?cancelled:(unit -> bool) -> deadline:Deadline.t -> arguments:Graded.Proof_method.argument list -> t ->
  Graded.Ident.t -> Graded.Tactics.goal -> Graded.Kernel.thm
(** Publish typed argument handles transactionally, reconstruct the result in
    the host and finalise it against the original
    goal and signature. A returned reference or successful worker status is
    never accepted as evidence of a proof. Every reference published during
    the invocation is withdrawn when it completes. *)

val stage : t -> int option
(** [Some n] pauses before source stage [n]; [None] is the final method server. *)

val advance : ?cancelled:(unit -> bool) -> deadline:Deadline.t -> t -> unit
(** Advance exactly one source stage, retaining private worker state. Kernel
    requests made by a failed initializer are rolled back and its worker closed. *)
