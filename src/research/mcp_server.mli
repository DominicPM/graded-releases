(** MCP protocol dispatch, independent of its transport and semantic service. *)
type tool = {
  name : string;
  description : string;
  input_schema : Graded_wire.Json.t;
  output_schema : Graded_wire.Json.t;  (** The JSON Schema of the tool's successful results. *)
  read_only : bool;  (** The tool changes nothing outside the server. *)
  destructive : bool;  (** The tool may overwrite or remove existing files. *)
  idempotent : bool;  (** Repeating a call with the same arguments has no further effect. *)
  prompt : Graded_wire.Json.t -> bool;
      (** Whether a call with these arguments must answer promptly however busy
          the call workers are, as a job's poll or the server's status must:
          it is served apart from them ({!Graded.Domain_budget.prompt_workers})
          and never waits behind their calls; when every prompt worker is busy
          it is refused at once, and the client may retry it. *)
  call : Graded_wire.Json.t -> Graded_wire.Json.t;
}
(** Tool results are structured JSON objects. A failed operation raises
    {!Tool_failure.Failed}, or an exception {!Tool_failure.of_exception}
    maps to a failure; it never returns a success-shaped error. *)

type session = {
  tools : tool list;  (** The session's tools. *)
  load : unit -> Graded_wire.Json.t;
      (** The server's load now, as the session sees it, which a call the
          server cannot take carries. *)
  finish : unit -> unit;  (** End the session, once its connection has closed. *)
}
(** One client's session of a service. *)

type phase =
  | New  (** Awaiting [initialize]. *)
  | Initializing  (** Initialized, awaiting the client's [notifications/initialized]. *)
  | Ready  (** Serving tools. *)

type t
val create : ?phase:phase -> ?load:(unit -> Graded_wire.Json.t) -> version:string -> tool list -> t
(** One client session with its own initialization lifecycle, starting in
    [phase] (default {!New}), as when a session another server began is
    carried over. [version] is the server's build, reported as
    [serverInfo.version]; the answer to [initialize] also carries
    instructions sketching the research workflow, from context to applied
    edit, and how a client paces itself by the [load] its results carry.
    The version of the protocol negotiated there decides the form of tool
    results and descriptions: from [2025-06-18], a result carries its value
    as [structuredContent] beside its text and a tool declares its
    [outputSchema]; before it, neither appears. [2025-03-26] is not served,
    since it requires JSON-RPC batches. [initialize] without a text
    [protocolVersion] is refused as invalid parameters (-32602). The tools
    capability declares [listChanged], and [logging], since a bridge sends
    its client [notifications/message] warnings, which [logging/setLevel]
    with a level of {!log_levels} chooses ({!logs}); a bridged session can
    move to an authority whose tools differ, and its bridge then says so
    with [notifications/tools/list_changed].
    A call refused for capacity before it reaches its tool carries [load]'s
    answer as its [load]. *)

val phase : t -> phase

val error : Graded_wire.Json.t -> int -> string -> Graded_wire.Json.t
(** [error id code message]: a JSON-RPC error response to the request [id]. *)

val log_levels : string list
(** The log levels a client may choose with [logging/setLevel], the least
    severe first: those of RFC 5424, from [debug] to [emergency]. *)

val logs : level:string -> string -> bool
(** Whether a client that chose [level] with [logging/setLevel] receives a
    log message of the given level: whether that is at least as severe. A
    connection receives every level until it chooses. *)

val structured_for : string option -> bool
(** Whether a client that asked [initialize] for this [protocolVersion]
    receives tool results with [structuredContent]: whether the version
    negotiated from it is [2025-06-18] or later. [true] for a client that
    has asked for none. *)

val failure : structured:bool -> tool_call:bool -> Graded_wire.Json.t -> int -> Tool_failure.t -> Graded_wire.Json.t
(** [failure ~structured ~tool_call id code failure]: the answer to the
    request [id] that failed before any tool could answer it, as a router
    gives it, in the shape a tool's failure has: for a tool call, a failed
    tool result ([isError]) whose value is {!Tool_failure.to_json}'s, with
    [structuredContent] when [structured]; for any other request, the
    JSON-RPC error [code] whose [message] is the failure's text and whose
    [data] is that value. A client thus reads the same stable [code] and
    [retryable] whichever process refused it. *)

val result_limit : int
(** Maximum encoded tool value, allowing for both content copies and escaping.
    A value beyond it is sent with its longest strings and arrays cut short
    and a [truncated] note ({!Research_truncate.fit}); only one that cannot be
    made to fit becomes a [response.unencodable] failure. *)

val receive : t -> Graded_wire.Json.t -> Graded_wire.Json.t option
(** Dispatch a JSON-RPC message. Notifications produce no response. This is
    the tool-call path's error boundary. A tool call's failure, an
    unexpected exception in it, or a resource it exhausts, such as the
    stack or memory, answers it with a failed tool result ([isError]) whose value is
    the {!Tool_failure.t} that {!Tool_failure.of_exception} gives, never a
    JSON-RPC error. Outside a tool call, a fault is a [-32603] error with
    the same description and an exhausted resource a [-32000] error saying
    which limit was reached. [Cancelled] and [Sys.Break] propagate. *)

val request_cancellation : unit -> (unit -> bool)
(** A test, callable from any domain, of whether the client has cancelled the
    tools/call request that the calling domain serves, with
    [notifications/cancelled] or by closing the connection. Outside a tool
    call the test is always [false]. *)

val request_waited : unit -> float
(** How long, in seconds, the tools/call request that the calling domain
    serves waited in the queue before a call worker took it; [0.] outside a
    tool call. *)

val report_progress : string -> unit
(** Report what the tools/call request that the calling domain serves is
    doing, as a [notifications/progress] message under the request's
    [_meta.progressToken], so that a client awaiting a long call sees it is
    alive. Without a token, or outside a tool call, nothing is sent. *)

type handoff = Call_pool.handoff = Register_call | Enqueue_task | Take_task | Run_task
(** Constructor-only fault-injection checkpoints immediately before queue or
    call ownership changes. They are not protocol options. *)

type connection
(** A session's transport: how responses are sent, and the tool calls running. *)

val connect : ?before_handoff:(handoff -> unit) -> t -> (Graded_wire.Json.t -> unit) -> connection
(** Serve the session, sending each response with the function, which may be
    called from any domain. [before_handoff] defaults to doing nothing.
    Registration and queue checkpoints run under a connection or queue lock:
    they must not block, reenter either table or acquire another lock. Raising leaves that
    ownership transfer uncommitted; a worker retries a failed take. [Run_task]
    runs before request-local setup; its failure completes the tracked call
    without running the tool. Cleanup is idempotent and cannot remove a
    newer call reusing the same JSON-RPC request ID. *)

val idle : connection -> bool
(** Whether the connection owns no queued, running or unreaped calls. *)

val handle : connection -> string -> unit
(** Dispatch one line of input. Malformed JSON receives a parse error. Each
    tools/call runs on a worker of the process's fixed pool of
    {!Graded.Domain_budget.call_workers}, so the connection keeps answering other
    requests meanwhile; a cancelled call sends no response. A call that finds
    every worker busy waits in a queue shared by every connection, in the
    order calls arrived, and a call cancelled while it waits is removed from
    the queue and never runs. A call whose tool says it must answer promptly
    ({!tool.prompt}) runs instead on one of
    {!Graded.Domain_budget.prompt_workers}, never queues, and counts against
    no connection's calls; when none is free it is refused at once. A connection has at most
    {!Graded.Domain_budget.calls_per_connection} calls running or queued while
    other connections of the process are open, and a lone one at most
    {!Graded.Domain_budget.call_workers}; the
    queue holds at most {!Graded.Domain_budget.queued_calls}, 64 MiB of
    encoded request payloads and, independently, 64 MiB of conservatively
    measured decoded JSON plus copied request-ID storage. Task bookkeeping
    is separately count-bounded; these allowances do not bound all process
    memory or running calls. A call beyond a
    bound is answered at once with a failed tool result whose [code] is
    [capacity] and whose [retryable] is [true]. Ordinary startup failure
    with no worker available also refuses immediately instead of retaining an
    unserviceable queued call. An accepted call whose setup fails receives
    its failure response before its registration is retired; compact resource
    and cancellation responses are prepared before admission. A call that raises
    [Cancelled] through {!receive} is answered with a [-32800] error;
    Response construction and sending share this boundary: an exhausted
    encoder or sender gets one compact failed-tool-result attempt, then
    finishes the call even if that transport attempt also fails. Every
    outcome restores request-local state and releases the worker; exhausted
    sends do not reduce the permanent worker pool. [Sys.Break] propagates
    from the next call this connection dispatches, or from {!disconnect}. *)

val oversized : connection -> unit
(** Answer a line that exceeded 16 MiB with a parse error. *)

val disconnect_seconds : float
(** How long {!disconnect} awaits the calls it cancels: 45 seconds, beyond
    the longest grace period of a research operation. *)

val disconnect : ?seconds:float -> connection -> unit
(** Withdraw every queued call, and cancel every running call and await its
    end for up to [seconds] (default {!disconnect_seconds}). A call still
    running then is reported on standard error and left to end on its own.
    The connection no longer counts among those open. *)

val encoded : Graded_wire.Json.t -> string
(** A message's JSON text within 16 MiB; a response that cannot be encoded
    becomes its request's error instead. *)

val serve : t -> in_channel -> out_channel -> unit
(** Bounded newline-delimited transport: {!Mcp_transport.read_lines} into {!handle}, with
    nonblocking input. Protocol output is written only to the supplied
    channel, through a queue of its own: sending a response or progress
    report never waits for the client, so a call worker, shared by every
    connection of the process, is never held by one that reads slowly. What
    the descriptor does not accept at once is written by the reading domain
    as the client drains it. Only a write error or more than {!Mcp_transport.output_limit}
    bytes left unread end the connection, shutting it down. At end of input
    every running call is cancelled and joined, and queued output is written
    for up to ten seconds more. *)

module For_test : sig
  val with_request_waited : float -> (unit -> 'a) -> 'a
  (** Run a transport-boundary regression with a specified worker wait,
      restoring the calling domain's request accounting on every exit. *)

  val connections : unit -> int
  (** Read-only live transport ownership count used by shared call admission.
      Internal lifecycle regression observation, with no callback or protocol
      option and no retained connection references. *)
end
