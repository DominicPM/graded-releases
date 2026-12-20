(** Incremental Content-Length framing for editor and extension streams.
    Sizes count bytes, not Unicode characters. A malformed frame poisons its
    decoder; create a new connection rather than guessing a recovery boundary. *)
type t
(** A decoder for one stream. *)

exception Error of string
(** A malformed or oversized frame, or a truncated stream. After it, the
    decoder rejects every further chunk. *)

val create : ?max_header:int -> ?max_body:int -> ?on_oversized:(int -> unit) -> unit -> t
(** A decoder whose header may be at most [max_header] bytes (default 8192,
    at least 4) and whose bodies at most [max_body] bytes (default 1 MiB).
    A header has exactly one Content-Length field of decimal digits, and
    printable ASCII fields ended by CRLF.  Without [on_oversized], a body
    longer than [max_body] is a malformed frame. With it, such a body is
    discarded as it arrives, since its well-formed header still marks where
    the next frame begins, and [on_oversized size] is called once it has
    been skipped. *)

val feed : t -> string -> string list
(** Consume a chunk and return complete bodies in order. Partial headers and
    bodies remain buffered. Header and body limits apply before allocation. *)

val finish : t -> unit
(** End-of-stream check; reject truncated headers or bodies. *)

val encode : string -> string
(** Frame one body: its Content-Length header, a blank line, then the body. *)

val header : string -> string
(** What precedes a body in its frame, for a writer that sends the body
    without copying it into the frame. *)
