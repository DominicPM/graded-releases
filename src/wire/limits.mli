(** The transport limits of each protocol, one record per protocol, used by
    both of its ends so that they agree: a message one end may send is one
    the other end accepts.

    [max_bytes] bounds a frame or line and the JSON text in it, in both
    directions. [max_depth] bounds nesting, also in both directions.
    [max_nodes] bounds the JSON values of a message parsed; it is not checked
    when encoding, so a sender learns of it from the receiver's refusal. *)

type t = { max_bytes : int; max_depth : int; max_nodes : int }

val worker : t
(** Between the host and an embedded-OCaml worker: 2 MiB, nesting 128 deep
    and 100,000 values. The host's {!Graded_host.Worker_process} and the
    worker's {!Graded_worker.Connection} both read and write under it. *)

val editor : t
(** The editor protocol (LSP) of [graded_lsp]: 16 MiB, nesting 128 deep and
    100,000 values. *)

val agent : t
(** The agent protocol (MCP) of [graded_mcp] and the research service: 16 MiB,
    nesting 128 deep and 100,000 values. A research checkpoint travels inside
    one message, so it is bounded by the same byte limit. *)

val parse : t -> string -> Json.t
(** {!Json.parse} under all three limits. *)

val encode : t -> Json.t -> string
(** {!Json.encode} under the byte and depth limits. *)

val decoder : ?on_oversized:(int -> unit) -> t -> Framing.t
(** A {!Framing} decoder whose bodies are at most [max_bytes]. *)
