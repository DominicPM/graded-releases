(** The router that serves one agent's MCP session from the live authority,
    while one accepts the attachment, and otherwise from a standalone
    service. The authority's side of the socket is {!Research_socket}. *)

type service = {
  session : Mcp_server.session;  (** The session the agent uses. *)
  issued : string -> bool;  (** Whether a string is a handle the service issued, to any session. *)
  marker : string;  (** Text every handle the service issues contains. *)
  empty : unit -> bool;  (** Whether no session holds a handle. *)
  close : unit -> unit;  (** Close the service, once its session has ended. *)
}
(** A standalone research service, with the session an agent uses. *)

val serve_agent : ?attach_to_authority:bool -> ?require_shared:bool -> ?require_build_match:bool ->
  ?allow_build_mismatch:bool -> ?on_attached:(Research_endpoint.endpoint -> unit) -> root:string -> build:string ->
  standalone:(fallback:(unit -> string) -> service) -> in_channel -> out_channel -> unit
(** Serve one agent's newline-delimited MCP session on these channels, routing
    each message to the live authority or to a standalone service. These
    channels require exclusive transport ownership; shared descriptor flags
    may remain nonblocking when the router returns.

    With [attach_to_authority] (default true), before each message that names
    no handle of the standalone service, the session attaches to the live
    authority if it is not attached already and one speaking its {!Research_wire.protocol}
    accepts it, of whatever build, preferring the editor endpoint to a
    headless one and calling [on_attached] each time it does. With
    [require_shared] (default false), missing/refused/disconnected
    authorities return protocol errors and never create a standalone
    service. An authority of another build than [build] serves the session's
    research, but its own rules would decide the style, structure and proof
    checks of its commits and applies, so it refuses [graded_commit]'s
    prepare and refresh and [graded_apply] with [commit.build_mismatch],
    unless [allow_build_mismatch] (default false), which the handshake
    passes on ({!Research_wire.peer}), accepts them; each receipt then says
    [buildMismatch]. The router says which on standard error and, once the
    client has initialized, in an MCP [notifications/message] of level
    [warning]. An editor of another build beside a headless authority of
    [build] yields to that authority. With [require_build_match] (default
    false) an authority of another build is refused for good instead, as one
    of another {!Research_wire.protocol} is. An authority that refused for good is not asked again until
    another takes the root; one that was {!Research_socket.Unavail} is asked again after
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
    service cannot serve, as when it cannot be created, is answered with its
    failure and routing continues; only lost protocol output, an
    interrupt or a cancellation ends the session. The standalone factory
    transfers a private session with no transport calls running; failed local
    setup disconnects an acquired transport, ends the session and closes its
    authority before the request is answered.

    A request naming a handle the standalone service issued, anywhere in its
    parameters, is always served there, so its handles, jobs and edit tokens
    remain usable while the session is attached. Once an authority accepts
    the session, a client with standalone handles is told that they keep
    that service, and is advised to checkpoint the branches it wants and
    release them; before each later message, a standalone service holding no
    handle and running no call is closed, so that an authority's return
    retires it as soon as its handles are released. If the attached authority
    goes away, its requests not yet answered are served again in the
    standalone service, except a tool call, whose outcome is unknown and which
    is answered with a [research.authority_lost] failure, and a request the
    client cancelled, which no one answers. The handles an authority that went
    away issued, which its accepting handshake marks
    ({!Research_socket.attachment}), are remembered as lost, for the last 16
    such authorities: a later request naming one, wherever it would go, is
    refused with [handle.lost], naming up to 20 of the lost handles it gives
    and why the authority was lost, rather than relayed to an authority or
    service that never issued them. Every request the router refuses
    itself is answered in the shape of a tool's failure
    ({!Mcp_server.failure}): a tool call as a failed tool result, and any
    other request as a JSON-RPC error carrying the failure as its [data], with
    the stable [code] and [retryable] of {!Tool_failure}:
    [research.unavailable] (retryable) when shared-only mode finds no
    authority, [capacity] (retryable) when the attachment's pending requests
    are full, [research.authority_lost] when the authority went away before
    answering, [handle.lost] for a request naming a lost authority's handles,
    and the failure of a standalone service that could not serve
    the request. No authority measured these, so they carry no [load]. A forwarding write waits for as long as the authority takes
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
