(** The handles of research objects, each owned by the connection's session
    whose call created it: no other session sees it, and it is released when
    that session ends. A handle is an opaque string naming its kind, the
    serving process and a serial number.

    The calling session is domain-local: a tool call sets it on every domain
    that runs on its behalf. *)

type 'value t
(** A table of handles to values of one type. *)

val limit : int
(** The handles one session may hold: 2048. *)

val byte_limit : int
(** The shared retained-source and payload allowance: 512 MiB. *)

val owner_byte_limit : int
(** The corresponding allowance per connection: 128 MiB. *)

type share = private {key : int; bytes : int}
(** Something a value retains that other values may retain as well, such as
    an immutable source snapshot or a theory several contexts are built
    over. A table charges it once, and once to each owner, however many of
    their handles retain it, until the last of them is released. *)

val source : Graded.Source.t -> share
(** A source snapshot, by its identity, charged
    {!Graded.Source.retained_bytes}. *)

val part : bytes:int -> share
(** A new retained object, of the nonnegative estimate [bytes], distinct
    from every other share: values share it by returning this same share. *)

val create : ?weight:('value -> int) -> ?retains:('value -> share list) -> ?kind_limit:(string -> int option) ->
  ?before_add_commit:(unit -> unit) -> ?before_end_commit:(unit -> unit) ->
  ?before_discard_commit:(unit -> unit) ->
  ?on_retire:('value -> unit) -> ?recovery:(string -> string) -> kind:('value -> string) -> unit -> 'value t
(** An empty table, whose handles name their value's [kind]. A value is
    charged its [weight] and the {!share}s it [retains]. [kind_limit]
    gives the most handles of a kind one session may hold, besides {!limit};
    by default there is no such bound.
    [before_add_commit] defaults to doing nothing. It can refuse publication
    after all allocations have prepared the new immutable accounting state;
    raising leaves every object, counter and attempt unchanged. It runs under
    the table lock and must not block, reenter the table or acquire another
    lock. These constructor-only failpoints have no MCP parameter.
    [before_end_commit] runs after preparing normal teardown; if it raises,
    the owner still retires and its value cells clear before propagation.
    [before_discard_commit] runs after an unsuccessful attempt's value cells
    have cleared and before allocating replacement accounting maps. Its fault
    leaves no attempt-created value graphs retained by the table.
    [on_retire] must be a preconfigured nonblocking callback, with no handle
    reentry, other lock or join. All retired cells clear even if it raises;
    the first callback error propagates after draining the owner or attempt.
    [recovery kind] is the advice a [handle.unknown] failure gives for a
    handle of that kind after reconnecting or a restart, the empty kind
    standing for a text that names none; by default, to restore a
    checkpoint. *)

(** {1 Sessions} *)

type pending_session
(** An unpublished, single-use session reservation belonging to one table. *)

val reserve_session : 'value t -> pending_session
(** Reserve a fresh owner ({!Research_owner.fresh}) without creating a live
    connection or retaining any value/source graph. Discarding a reservation
    only leaves an owner unused. *)

val pending_owner : pending_session -> Research_owner.t
(** The namespace that construction can capture before activating a session. *)

val activate_session : 'value t -> pending_session -> unit
(** Atomically publish a fully constructed connection. All map allocation
    precedes publication; a ticket cannot be reused or activated in another
    table. Callers coordinate scheduler admission in scheduler-to-handles order. *)

val open_session : 'value t -> Research_owner.t
(** A new session, holding no handles. *)

val current : unit -> Research_owner.t option
(** The session of the call running on this domain. *)

val set_current : Research_owner.t option -> unit
(** Set the session of the call running on this domain. *)

val with_current : Research_owner.t option -> (unit -> 'a) -> 'a
(** Run with this handle namespace, restoring the preceding namespace before
    exception reporting. Installs the stack guard before changing ownership. *)

val session : unit -> Research_owner.t
(** {!current}, raising [Invalid_argument] outside a session. *)

val current_client : unit -> string option
(** The client tag of the call running on this domain, if it gave one. *)

val with_client : string option -> (unit -> 'a) -> 'a
(** Run as the client with this tag, or as an untagged call, restoring the
    preceding tag before exception reporting. Several agents may share a
    session, each tagging its calls: a handle records the tag of the call
    that added it, and a tagged call gets, lists and releases only the
    handles its tag added, while an untagged call sees every handle of its
    session. *)

val end_session : 'value t -> Research_owner.t -> 'value list
(** Retire this owner idempotently, returning values for disposal outside the
    lock on a normal close. Preallocated cleanup drops only this owner's
    value cells and requests nonblocking cancellation even if immutable-map
    preparation fails. Dead owners cannot create or retrieve handles.
    Remaining ID/charge metadata reconciles transactionally before the next
    mutation; it retains no value/source graph. *)

(** {1 Handles} *)

type id = private string
(** A handle, as {!add} issues it and {!id} reads it back from a client's
    text. *)

val id : 'value t -> string -> id
(** The handle a client's text names, if it has the form of one this table
    issues ({!issued}), whether or not it is still held; otherwise raises
    {!Tool_failure.Failed} with [handle.unknown], as {!get} does for a handle
    not held. *)

val add : 'value t -> 'value -> id
(** A new handle to the value for the calling session. Within a bounded
    operation's attempt, the handle is recorded as the attempt's. An
    abandoned attempt or a session that has ended creates none: it is
    cancelled instead. Raises
    {!Tool_failure.Failed} with [handle.limit] when the session holds
    {!limit} handles, or as many of the value's kind as its [kind_limit]
    allows, and with [handle.memory_limit] when its charge exceeds an
    allowance of {!retained_bytes}. Publication and accounting are atomic on every
    exception, including [Out_of_memory]; failed additions retain no value
    and consume neither quota nor an opaque handle serial. *)

val resize : 'value t -> id -> weight:int -> unit
(** Replace the nonnegative payload reservation of a handle owned by the
    calling session. Share reservations are unchanged. A quota refusal
    ([handle.memory_limit]), unknown/foreign handle ([handle.unknown]) or
    allocation failure leaves the value and every counter unchanged. *)

val issued : 'value t -> string -> bool
(** Whether a string has the form of a handle this table issues, whether or
    not it is still held: the table's handles share a {!marker} no other
    table's do. *)

val marker : 'value t -> string
(** The text every handle of the table contains, unique to it. *)

val get : 'value t -> id -> 'value
(** The value of a handle the calling session holds, which the calling
    client sees ({!with_client}); otherwise raises {!Tool_failure.Failed}
    with [handle.unknown], naming the client that added it when another
    client of the session did. *)

val owned : 'value t -> (id * 'value) list
(** The handles the calling session holds, which the calling client sees,
    and their values. *)

val remove : 'value t -> id -> unit
(** Release a handle, whichever session holds it; nothing if none does. *)

val release : 'value t -> ((id * string option * 'value) list -> id list) -> (id * 'value) list
(** [release table plan] releases the handles that [plan], given every
    handle the calling session holds that the calling client sees, with the
    tag of the client that added it, names, all at once with respect to
    every other change to the table, returning their names and values in
    order. Disposal, joining jobs and callbacks using another lock run on
    these returned values after this function has released the table lock.
    [plan] runs under that lock: it must only validate and select names,
    never block or acquire another lock. Raising refuses the whole release;
    naming a handle outside the session likewise refuses it. *)

val discard : 'value t -> Research_attempt.t -> unit
(** Retire only the handles an attempt created, clearing all their value cells
    before allocating accounting replacements. Retirement callbacks run once
    per remaining value and all cells drain even if a callback raises. Input
    handles and other attempts remain live. Repeated discard is harmless. *)

val complete : 'value t -> Research_attempt.t -> unit
(** Keep the handles a successful attempt created. *)

(** {1 Counts} *)

val held : 'value t -> Research_owner.t -> int
(** The handles a session holds. *)

val total : 'value t -> int
(** The handles all sessions hold. *)

val sessions : 'value t -> int
(** The sessions open. *)

val pending_attempts : 'value t -> int
(** The running attempts that have created handles. *)

val values : 'value t -> 'value list
(** The values of every handle, whichever session holds it. *)

val retained_bytes : 'value t -> int
(** The weights of live handles plus their retained shares, accounting for
    a shared immutable snapshot or part only once, globally and per owner,
    using {!Graded.Source.retained_bytes} for a source's record, text, URI
    and line index.
    After failed retirement this charge conservatively includes empty dead
    metadata until the next successful mutation reconciles it.
    A table permits
    512 MiB in total and each connection 128 MiB, independently of its object
    count. The default weight is zero for clients that track only counts. *)
