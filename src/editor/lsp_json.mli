(** JSON projections for the editor protocol. Logical objects are rendered as
    text and locations; no editor message can manufacture a theorem. *)
val position : Graded.Source.position -> Graded_wire.Json.t
(** An LSP [Position]: zero-based line and UTF-16 character. *)

val read_position : Graded_wire.Json.t -> Graded.Source.position
(** Read an LSP [Position]; raises {!Graded_wire.Json.Schema} when it is
    malformed. *)

val range : Graded.Source.range -> Graded_wire.Json.t
(** An LSP [Range] in the UTF-16 coordinates of the range's source, or of
    the source that succeeds it where a recheck left its theory's interface
    unchanged ({!Graded.Source_forwarding}). *)

val location : Graded.Source.range -> Graded_wire.Json.t
(** An LSP [Location]: the URI and {!range} of the range, moved as {!range}
    moves it. *)

val sentence : string -> string
(** The editor-facing message style: a sentence starting with a capital
    letter and ending with a full stop, without a leading internal operation
    name such as [Source.offset:]. Text of several lines keeps its lines as
    they are and gains no full stop, since what follows the first line is
    quoted material such as compiler output. Idempotent. *)

val cite : Graded.Source.range -> string
(** The start of a range as the editor layer cites locations to people:
    [File.grd:line:column], with the file's decoded base name and one-based
    line and UTF-16 column. *)

val diagnostic : related:bool -> Graded.Diagnostic.t -> Graded_wire.Json.t
(** An LSP [Diagnostic] with the diagnostic's code and severity. Its message
    and every related message are presented by {!sentence}, followed by the
    details on their own lines. Each resulting message is bounded to 32 KiB,
    with a visible notice if details are truncated. Related information is included only when
    [related] says the client supports it. A diagnostic that marks unused
    text, such as [statement.unused_premise], is a hint tagged [Unnecessary]
    (LSP tag 1), so the client fades its range. Advice that needed text could
    be written otherwise, [notation.available], is a hint without a tag, which
    a client shows subtly without fading the text. *)

val response : Graded_wire.Json.t -> Graded_wire.Json.t -> Graded_wire.Json.t
(** [response id result] is a JSON-RPC success response. *)

(** The JSON-RPC and LSP error codes the server answers with; see
    [docs/editor-protocol.md]. *)
type error_code =
  | Parse_error  (** -32700: the message is not JSON. *)
  | Invalid_request  (** -32600: not a valid JSON-RPC message, or the server has shut down. *)
  | Method_not_found  (** -32601: no such request, or one this server cannot answer. *)
  | Invalid_params  (** -32602: the parameters are malformed or name nothing the server has. *)
  | Internal_error  (** -32603: a defect of the server; the session remains open. *)
  | Server_not_initialized  (** -32002: the client has yet to initialise the server. *)
  | Request_cancelled  (** -32800: the client cancelled the request. *)
  | Content_modified  (** -32801: the source or proof state has changed since it was asked about. *)
  | Request_failed  (** -32803: a valid request the server cannot carry out; the message says why. *)

val error_number : error_code -> int
(** The code's number on the wire. *)

val error : Graded_wire.Json.t -> error_code -> string -> Graded_wire.Json.t
(** [error id code message] is a JSON-RPC error response. *)

val notification : string -> Graded_wire.Json.t -> Graded_wire.Json.t
(** [notification method params] is a JSON-RPC notification. *)


(** The severity of a [window/logMessage], as the protocol's [MessageType]
    numbers it. *)
type severity = Error | Warning | Info | Log

val log : severity -> string -> Graded_wire.Json.t
(** [log severity text] is a [window/logMessage] notification of [text]. *)
