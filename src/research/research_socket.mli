(** Per-user local transport for MCP clients sharing a research authority.

    The transport is a Unix-domain socket in a directory private to the
    current user, so only that user's processes can attach.

    Before any MCP message, an attaching process and the authority exchange
    their bridge {!protocol} and builds in a one-line handshake. An agent
    attaches to an authority of any build speaking its protocol, preferring an
    editor to a headless authority, within the same
    {!Graded.Domain_budget.clients} allowance. A required shared connection
    never creates a local authority if either endpoint is unavailable.

    Buffer queries always address the editor endpoint, from any build: which
    of some files have unsaved changes in the editor, and which documents it
    holds open. Their forms are fixed for good, so that a standalone service
    can apply edits safely beside an editor it cannot attach to, and read
    its buffers. *)
type t
type endpoint = Editor | Headless
(** Separate endpoints let a headless research authority coexist with an
    editor whose actual unsaved buffers must still guard source publication. *)

val protocol : int
(** The bridge protocol: the handshake, and what the router relies on in
    the messages it relays, which is their newline framing and the top-level
    [id], [method], [params] and [result] members of MCP JSON-RPC. Builds
    speaking one protocol attach to each other, so that a rebuilt authority
    keeps serving bridges started before it. It changes whenever any of
    these does. *)

val endpoint_path : endpoint -> root:string -> string
(** Private same-user endpoint for the physical source root. *)

val path : root:string -> string
(** Deterministic editor socket in a private directory, for a physical root.
    Raises [Failure] when that directory is not private to the current user. *)

type buffer = { uri : string; version : int; text : string }
(** A document an editor holds open: its URI, the editor's version and the
    text of its buffer, saved or not. *)

exception Occupied
(** Another process is the authority for the root. *)

val listen : ?wait:float -> ?endpoint:endpoint -> ?buffers:(unit -> buffer list) -> root:string -> build:string ->
  unsaved:(string list -> string list) ->
  (unit -> Mcp_server.session) -> t
(** Bind an exclusive socket ([Editor] by default). Each client is served by a session
    of its own, which the function creates, and which ends once the
    connection closes. A connection whose session has ended is reclaimed
    while the listener waits for the next one, within the same delay as
    accepting one, so that its client observes the end without waiting for
    another client to arrive. Wait up to [wait] seconds (default none) for
    an existing authority to release the root, then refuse it with {!Occupied};
    never unlink a live socket, even while holding the root's lock, nor treat
    a lock file that has been replaced at its path as held. A client of
    another {!protocol} is refused for good, and one beyond the
    {!Graded.Domain_budget.clients} served at once, or one that cannot be
    tracked or given a domain, is refused for now, each with the reason.
    [build] identifies this authority in the handshake and its refusals.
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
    join their workers, so that the root is free before any is drained.
    Idempotent. Every client and descriptor is drained even if the listener,
    a client or a close checkpoint raises; the first error then propagates,
    with [Sys.Break] taking priority. No listener lock spans a callback/join. *)

type claim
(** A listener being pursued while another process holds the root, as the
    server of a restarted editor waits for its predecessor to release it. *)

val claim : ?interval:float -> ?report:(string -> unit) -> ?endpoint:endpoint -> ?buffers:(unit -> buffer list) ->
  root:string -> build:string ->
  unsaved:(string list -> string list) -> (unit -> Mcp_server.session) -> claim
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
  | Attached of Unix.file_descr  (** The authority accepted the handshake. *)
  | Refused of string
      (** An authority listens but will never accept this bridge, for this
          reason, as when it speaks another {!protocol}. *)
  | Unavailable of string
      (** An authority listens but cannot take the bridge now, for this
          reason: it refused for its capacity, or did not complete the
          handshake, as when it is too busy to answer in time or is exiting. *)
  | Absent  (** No authority listens. *)

val attach : root:string -> build:string -> attachment
(** Connect to the live authority and complete the handshake as [build],
    speaking {!protocol}.
    Only {!Attached} transfers descriptor ownership; every failed handshake,
    including allocation failure or cancellation, closes it before propagating. *)

val attach_to : endpoint -> root:string -> build:string -> attachment
(** Connect to one explicit authority endpoint with the same checks. *)

type buffers =
  | No_editor  (** No authority listens for the root. *)
  | Unsaved of string list  (** The URIs asked about whose buffers have unsaved changes; often none. *)
  | Unknown of string  (** An authority listens but did not answer, for this reason, as one built before the query would not. *)

val unsaved : ?editor:bool -> root:string -> string list -> buffers
(** Ask every language server for the root, whatever its build, which of
    these URIs have unsaved changes in its editor: the live authority at the
    editor endpoint, unless [editor] is false (default true), as when the
    asker is that authority, and every other process's window socket
    ({!open_window}), as a server in another window of the same folder,
    which waits for the endpoint, has. Each is given 10 s to answer. The
    answer is {!Unknown} if any of them does not answer, the URIs any
    reports otherwise, and {!No_editor} if none listens. A window socket no
    process listens at, left by a server that has ended, is not asked, and
    is removed once its process is gone. *)

val open_buffers : ?editor:bool -> root:string -> unit -> buffer list * string list
(** Ask every language server for the root, whatever its build, which
    documents its editor holds open, as {!unsaved} asks, with [editor] as
    there: the buffers, a document open in several editors taken from the
    first to answer, and why each server that gave none did not. Each is
    given 10 s to answer. *)

val editors : root:string -> bool
(** Whether a language server of another process, of any build, holds a
    window socket for the root ({!open_window}). *)

type window
(** A language server's own socket answering buffer queries, which it
    holds whether or not it holds the editor endpoint. *)

val open_window : ?buffers:(unit -> buffer list) -> root:string -> unsaved:(string list -> string list) -> unit -> window
(** Answer buffer queries at this process's window socket for the root, in
    the private socket directory, as the editor endpoint answers them, with
    [unsaved uris]: those of the URIs whose buffers differ from their files,
    and with [buffers ()] for the documents open.
    They are answered on a domain of the window's own, so that a server busy
    in its own loop still answers within the asker's wait of 10 s;
    [unsaved] and [buffers] must therefore be safe to call from another
    domain, as the editor endpoint's are. *)

val close_window : window -> unit
(** Remove the socket, stop answering and join the window's domain, within
    a fifth of a second unless a query is being answered. Idempotent. *)

type service = {
  session : Mcp_server.session;  (** The session the agent uses. *)
  issued : string -> bool;  (** Whether a string is a handle the service issued, to any session. *)
  marker : string;  (** Text every handle the service issues contains. *)
  empty : unit -> bool;  (** Whether no session holds a handle. *)
  close : unit -> unit;  (** Close the service, once its session has ended. *)
}
(** A standalone research service, with the session an agent uses. *)

val serve_agent : ?attach_to_authority:bool -> ?require_shared:bool -> ?on_attached:(endpoint -> unit) -> root:string -> build:string ->
  standalone:(fallback:(unit -> string) -> service) -> in_channel -> out_channel -> unit
(** Serve one agent's newline-delimited MCP session on these channels, routing
    each message to the live authority or to a standalone service. These
    channels require exclusive transport ownership; shared descriptor flags
    may remain nonblocking when the router returns.

    With [attach_to_authority] (default true), before each message that names
    no handle of the standalone service, the session attaches to the live
    authority if it is not attached already and one speaking its {!protocol}
    accepts it, of whatever build, preferring the editor endpoint to a
    headless one and calling [on_attached] each time it does. With
    [require_shared] (default false), missing/refused/disconnected
    authorities return protocol errors and never create a standalone
    service. An authority that refused for good is not asked again until
    another takes the root; one that was {!Unavailable} is asked again after
    a delay doubling from a quarter of a second to ten seconds. An authority
    joining a session already begun is given the client's [initialize]
    again, and is told the client is initialized if it was; the answer is
    dropped, so the client need not initialize again.

    A message is otherwise served by the standalone service
    [standalone ~fallback] creates the first time it is needed, which serves
    it until the end of input, when its [finish] is called. [fallback] tells
    the service, at any time, why it rather than a shared authority serves
    the session, which its status reports to the agent; the reason is also
    reported on standard error. Initialization, pings and notifications
    never create one: while there is none they are answered by the router,
    except in shared-only mode, which refuses them. A request that would
    create one, or in shared-only mode be refused, while the session has had
    an authority first waits up to five seconds for an authority to accept
    the session, as across a restart of the editor's server. A request the standalone
    service cannot serve, as when it cannot be created, is answered with a
    JSON-RPC error and routing continues; only lost protocol output, an
    interrupt or a cancellation ends the session. The standalone factory
    transfers a private session with no transport calls running; failed local
    setup disconnects an acquired transport, ends the session and closes its
    authority before the request is answered.

    A request naming a handle the standalone service issued, anywhere in its
    parameters, is always served there, so its handles, jobs and edit tokens
    remain usable while the session is attached. If the attached authority
    goes away, its requests not yet answered are served again in the
    standalone service, except a tool call, whose outcome is unknown and which
    is answered with an error, and a request the client cancelled, which no
    one answers. A forwarding write waits for as long as the authority takes
    to read it: only a closed connection, never a slow authority, ends the
    attachment. A forwarding write failure also leaves a tool's outcome
    unknown: even an interrupted write may have delivered the request, so the
    router never retries that tool locally. The router follows each message by
    its top-level [id] and [method], and builds the rest of a request only when it contains the
    standalone service's handle [marker].
    At end of input, every running call is cancelled and joined, and an
    attached authority's half of the connection is awaited for up to ten
    seconds, so that the answers it has still to send reach the client before
    this returns. A retired bridge reader is joined before the next attachment
    attempt, so that one request after another reattaches at once. A bridge
    reader starts only after complete publication, and reconnect waits until
    the prior reader is joined. Shutdown owns a separate control descriptor
    until joining; bridge-reader joins occur outside the routing lock. An empty
    standalone authority is probed and closed outside that lock, with an idle
    and unchanged-route recheck before detaching ownership. One bounded logical
    routing owner serializes input and arrival-ordered fallback replay. Waiting
    for it releases the physical routing mutex; diagnostics, output and service
    callbacks run without that mutex, and joins run outside logical ownership.
    A fatal bridge-reader failure freezes pending-response ownership and emits
    prepared unknown-outcome
    errors where output remains usable, then ends the connection even when stdin
    stays open. Pending requests have independent 64 MiB wire/resident limits;
    resident charging includes copied IDs and prepared failure envelopes, not a
    hard bound on all transport or process memory. *)

module For_test : sig
  type checkpoint = Input_opened | Output_opened | Session_created | Before_client_spawn | After_client_spawn
    | Listener_lock_owned | Listener_bound | Before_listener_spawn | After_listener_spawn
    | Listener_poll | Listener_joined | Client_joined | Socket_closed | Lock_closed
    | Attach_connected | Attach_sent | Attach_answered | Buffers_connected | Buffers_sent | Buffers_answered
    | Before_bridge_spawn | After_bridge_spawn | Before_bridge_channel | Bridge_channel_opened
    | Local_service_created | Local_state_created | Local_connection_created | Local_before_publish | Bridge_retired
    | Bridge_before_response | Bridge_before_reply | Bridge_after_reply | Bridge_before_failure_write | Bridge_forwarded | Route_waiting
  val with_checkpoint : (checkpoint -> unit) -> (unit -> 'a) -> 'a
  (** Scoped internal checkpoints for transport ownership.
      Listeners and agent transports capture constructor callbacks, including
      local setup on bridge-reader domains; attachment/query checkpoints use
      only the calling domain's current callback. Production uses no-ops.
      [Route_waiting] runs before waiting for logical routing ownership and
      without its physical mutex; it must not reenter the transport. Other
      checkpoints inside ownership locks must not block or reenter it.
      No MCP parameter or process-global request callback registry. *)
end
