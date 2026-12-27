(** Per-user local transport for MCP clients sharing a research authority.

    The transport is a Unix-domain socket in a directory private to the
    current user, so only that user's processes can attach.

    Before any MCP message, an attaching process and the authority exchange
    their bridge {!Research_wire.protocol} and builds in a one-line handshake,
    in which the agent also says whether it accepts edits checked by an
    authority of another build ({!Research_wire.peer}). An agent
    attaches to an authority of any build speaking its protocol, preferring an
    editor to a headless authority, within the same
    {!Graded.Domain_budget.clients} allowance. A required shared connection
    never creates a local authority if either endpoint is unavailable.

    Buffer queries ({!Research_buffers}) always address the editor endpoint,
    from any build. *)
type t
exception Occupied
(** Another process is the authority for the root. *)

val listen : ?wait:float -> ?endpoint:Research_endpoint.endpoint -> ?buffers:(unit -> Research_buffers.buffer list) ->
  ?marker:string -> root:string -> build:string ->
  unsaved:(string list -> string list) ->
  (Research_wire.peer -> Mcp_server.session) -> t
(** Bind an exclusive socket ([Editor] by default). Each client is served by a session
    of its own, which the function creates for the peer its handshake
    describes, and which ends once the
    connection closes. A connection whose session has ended is reclaimed
    while the listener waits for the next one, within the same delay as
    accepting one, so that its client observes the end without waiting for
    another client to arrive. Wait up to [wait] seconds (default none) for
    an existing authority to release the root, then refuse it with {!Occupied};
    never unlink a live socket, even while holding the root's lock, nor treat
    a lock file that has been replaced at its path as held. A client of
    another {!Research_wire.protocol} is refused for good, and one beyond the
    {!Graded.Domain_budget.clients} served at once, or one that cannot be
    tracked or given a domain, is refused for now, each with the reason.
    [build] identifies this authority in the handshake and its refusals;
    [marker], the text every handle its sessions issue contains
    ({!Research_handles.marker}), is given in an accepting handshake, so that
    a bridge that loses this authority can tell its handles from those of
    the next one.
    A buffer query, from a process of any build, is answered with [unsaved
    uris]: those of the URIs whose editor buffers differ from their files;
    a query for open buffers with [buffers ()], or refused if [buffers] is
    absent or raises. A connection that begins with none of these is closed unanswered.
    A connection that cannot be accepted, as when descriptors run out, never
    stops the listener. Tracking storage uses the same bounded connection
    allowance. A spawned client waits until its domain handle is published;
    failed handoff aborts and joins it before returning. Reaping detaches
    ownership under the listener lock and joins outside it. *)

val connected : t -> int
(** The connections the listener has accepted whose sessions have not yet
    ended. *)

val stop : t -> unit
(** Stop accepting clients and release the root: unlink the socket while
    still holding its lock, then close both, so that another process can
    listen at once. Connected clients are served until {!close}. Idempotent;
    the first error propagates, with [Sys.Break] taking priority. *)

val close : t -> unit
(** {!stop} if not yet stopped, then shut down the clients' connections and
    join their workers, so that the root is free before any is drained. A
    client that has not ended 60 seconds after the shutdown is reported on
    standard error and left to end on its own.
    Idempotent. Every client and descriptor is drained even if the listener,
    a client or a close checkpoint raises; the first error then propagates,
    with [Sys.Break] taking priority. No listener lock spans a callback/join. *)

type claim
(** A listener being pursued while another process holds the root, as the
    server of a restarted editor waits for its predecessor to release it. *)

val claim : ?interval:float -> ?report:(string -> unit) -> ?endpoint:Research_endpoint.endpoint -> ?buffers:(unit -> Research_buffers.buffer list) ->
  ?marker:string ->
  root:string -> build:string ->
  unsaved:(string list -> string list) -> (Research_wire.peer -> Mcp_server.session) -> claim
(** Try to {!listen} at once and, while the root is {!Occupied}, again on each
    {!pursue} at least [interval] seconds (default 1) after the last attempt.
    [report] receives a sentence when the claim first waits, when it binds
    after waiting, and when it gives up because the socket cannot be made,
    as when its directory is not private. *)

val pursue : claim -> float option
(** Try again if an attempt is due. The seconds until the next is due, or
    [None] once the claim is bound, abandoned or given up. *)

val claimed : claim -> t option
(** The listener, once bound. *)

val abandon : claim -> unit
(** Never try again, and {!stop} the listener if it is bound. *)

type attachment =
  | Attached of { descriptor : Unix.file_descr; build : string; marker : string option }
      (** The authority, of this build, accepted the handshake, saying what
          text its handles contain, if it said. *)
  | Refused of string
      (** An authority listens but will never accept this bridge, for this
          reason, as when it speaks another {!Research_wire.protocol}. *)
  | Unavailable of string
      (** An authority listens but cannot take the bridge now, for this
          reason: it refused for its capacity, or did not complete the
          handshake, as when it is too busy to answer in time or is exiting. *)
  | Absent  (** No authority listens. *)

val attach : root:string -> build:string -> attachment
(** Connect to the live authority and complete the handshake as [build],
    speaking {!Research_wire.protocol}.
    Only {!Attached} transfers descriptor ownership; every failed handshake,
    including allocation failure or cancellation, closes it before propagating. *)

val attach_to : ?allow_build_mismatch:bool -> Research_endpoint.endpoint -> root:string -> build:string -> attachment
(** Connect to one explicit authority endpoint with the same checks, saying
    in the handshake whether the bridge accepts edits checked by an
    authority of another build ([allow_build_mismatch], default false;
    {!Research_wire.peer}). *)
