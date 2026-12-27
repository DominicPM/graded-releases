(** The lines two processes of the bridge protocol exchange over a socket:
    the attachment handshake, a buffer query and its answer, and the MCP
    messages the router relays. The authority ({!Research_socket}) and the
    router ({!Research_bridge}) read and write them only through these. *)

val protocol : int
(** The bridge protocol: the handshake, and what the router relies on in
    the messages it relays, which is their newline framing and the top-level
    [id], [method], [params] and [result] members of MCP JSON-RPC. Builds
    speaking one protocol attach to each other, so that a rebuilt authority
    keeps serving bridges started before it. It changes whenever any of
    these does, except by a member that a peer without it can ignore, such
    as the [handleMarker] of an accepting handshake. Each handshake and query is one JSON line, read a byte at a
    time so that nothing after it is consumed. *)

type peer = {
  build : string;  (** Its build, as its handshake names it, or ["unknown"]. *)
  allow_build_mismatch : bool;
      (** Whether it accepts edits prepared and applied by an authority of
          another build ([allowBuildMismatch] in its handshake). *)
}
(** A process attached to an authority by the bridge handshake. *)

val handshake_bytes : int
(** The longest handshake or query line, and what a refused peer's input is
    discarded up to. *)

val handshake_seconds : float
(** How long a handshake line, or a buffer query's answer, may take to arrive. *)

val read_line : Unix.file_descr -> string option
(** One line of at most {!handshake_bytes}, without its newline, read within
    {!handshake_seconds} a byte at a time; [None] when it is longer, late, or
    the peer closed first. *)

val read_to_close : Unix.file_descr -> string option
(** Everything the peer sends until it closes, trimmed, when it fits the agent
    transport's byte bound within {!handshake_seconds}: the answer to a buffer
    query, which may be long. [None] when it does not. *)

val write_all : Unix.file_descr -> string -> unit
(** {!Mcp_transport.write_all} with its default bound, raising
    [Unix.Unix_error] when the peer does not read in time. *)

val relay_all : Unix.file_descr -> string -> unit
(** A relayed line waits for as long as its authority takes to read it: a slow
    authority is not a departed one, which closes its connection. *)

val send_line : Unix.file_descr -> (string * Graded_wire.Json.t) list -> unit
(** Write the members as one JSON object and a newline, as {!write_all}. *)

val parse_line : string -> Graded_wire.Json.t option
(** A line parsed within the transport's own bounds, so that the router
    follows every message the session could send or receive: requests within
    the agent protocol's limits, and responses, which the session nests a few
    levels deeper and whose values it does not count. *)

val line_members : string list -> string -> (string * Graded_wire.Json.t) list
(** The named top-level members of a line, read within the same bounds
    without building the rest of it, such as a call's arguments or a result:
    all the router follows of most messages. *)

val member : string -> Graded_wire.Json.t -> Graded_wire.Json.t option
(** A member of an object; a value that is not an object has none, rather than
    a schema error, as the router forwards whatever it cannot read. *)

val text : string -> Graded_wire.Json.t -> string option
(** A member that is a string. *)

val strings : Graded_wire.Json.t option -> string list option
(** Only an array of strings is a list of strings. *)

val refusal : build:string -> retry:bool -> string -> (string * Graded_wire.Json.t) list
(** The members of a refused handshake, with the refusing authority's
    {!protocol}, its [build] and the [reason]. [retry] is whether the router
    may try again while the same authority runs: only its capacity, never its
    protocol, can change. *)
