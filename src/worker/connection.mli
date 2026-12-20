(** One explicit connection from an extension worker to the kernel service.
    The worker receives only descriptions and checked references. *)
type t

exception Error of string

val create : input:in_channel -> output:out_channel -> t
(** Transfer ownership of the channels to a connection confined to this domain. *)

val stdio : unit -> t
(** Move the protocol to private copies of stdin and stdout, then redirect
    ordinary stdout to stderr, so that user printing cannot corrupt protocol
    frames, and stdin to [/dev/null], so that programs the worker runs cannot
    read them. *)

val close : t -> unit

val receive : t -> Graded_wire.Json.t

val send : t -> Graded_wire.Json.t -> unit
(** Flush ordinary output first, so the host has it before the message. *)

val call : t -> 'a Graded.Kernel_rpc.request -> 'a
(** Synchronous request with an exact reply-ID check, its result read by the
    request's reply schema. A refusal, or a malformed or mismatched reply,
    raises {!Error}; a reply's contents are never taken as kernel objects. *)
