(** A lock for long work, such as a theory load, whose waiters block without
    spinning yet still observe their own cancellation, and can learn who
    holds it.

    A waiter sleeps until the lock is released or someone calls {!wake};
    each time it wakes it polls its cancellation. Whoever cancels a request
    that may be waiting must therefore call {!wake}. *)
type t

val create : unit -> t

val with_lock : ?on_wait:(string -> unit) -> poll:(unit -> unit) -> holder:string -> t -> (unit -> 'a) -> 'a
(** Run the action holding the lock, described meanwhile as [holder]. While
    another holds it, [on_wait] is called once with that holder's
    description, and the caller waits, calling [poll] before each wait;
    whatever [on_wait] or [poll] raises is propagated without taking the
    lock. Neither runs with the lock's internal mutex held, so either may
    block or take other locks, and a release or {!wake} while [poll] runs is
    not missed. The lock is released however the action ends. Not
    reentrant. *)

val attempt : ?nonblocking:bool -> holder:string -> t -> (unit -> 'a) -> 'a option
(** Run the action holding the lock, as {!with_lock} does, if no one holds
    it; otherwise return [None] without waiting for the holder or polling.
    With [nonblocking:true], also refuse immediately if the brief internal
    bookkeeping mutex is busy. The default waits for that mutex so callers
    publishing deferred work can rely on an existing holder to flush it. *)

val wake : t -> unit
(** Wake every waiter, so that each polls its cancellation now. *)

val holder : t -> string option
(** The description of the current holder, if any. *)
