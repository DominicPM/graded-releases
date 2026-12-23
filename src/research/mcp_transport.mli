(** The byte transport beneath MCP: newline-delimited lines in and out of a
    descriptor, with the bounds that keep one slow or absent peer from
    holding a worker or memory without limit. Protocol dispatch is
    {!Mcp_server}'s; nothing here reads a message. *)

type line = Line of string | Oversized

val read_lines : ?stopped:(unit -> bool) -> in_channel -> (line -> unit) -> unit
(** Deliver each newline-delimited line of the input until its end, a line
    longer than 16 MiB as {!Oversized}. Without [stopped], blocking behavior
    is unchanged. Supplying a cheap, thread-safe stop query requires exclusive
    transport ownership: it sets the input descriptor nonblocking, polls while
    idle, and drops unfinished or not-yet-delivered lines when stopped. Channel
    buffers are consumed before descriptor waits; interrupted waits retry.
    Flags are not restored: duplicated socket descriptors share them, and a
    writer may still require nonblocking I/O. Callback exceptions
    propagate to the owning transport scope. *)

val read_lines_using : stopping:(unit -> bool) -> wait:(unit -> unit) -> in_channel -> (line -> unit) -> unit
(** The reader beneath {!read_lines}: [wait] blocks briefly until the
    descriptor may be readable, and [stopping] drops undelivered input. A
    transport that also writes uses [wait] to write what its peer has made
    room for. *)

val write_all : ?seconds:float -> Unix.file_descr -> string -> unit
(** Write a complete payload with a ten-second default deadline; [infinity]
    waits for as long as the reader takes. Sets the descriptor nonblocking.
    A timeout raises [Unix_error (ETIMEDOUT, _, _)]; a closed reader raises
    the write's own error, such as [EPIPE]. {!read_lines} also accepts the
    nonblocking input descriptor of a bidirectional socket. *)

val output_limit : int
(** The most protocol output, in bytes, that a client that is not reading may
    leave queued for it: four times the message limit. *)

val process_output_limit : int
(** The most protocol output, in bytes, queued for all the process's clients
    together, charged as it is queued and uncharged as it is written or its
    connection ends: sixteen times the message limit. A connection whose
    message would pass it is shut down like one that passes {!output_limit}. *)

val drain_seconds : float
(** What a closed input's client still has to read the output queued for it:
    ten seconds. *)

(** A connection's queue of output, for a transport whose own domain writes
    what the client has made room for. *)
module Output : sig
  type t

  val create : Unix.file_descr -> t
  (** A queue for the descriptor, which it sets nonblocking. *)

  val send : t -> string -> unit
  (** Queue one line and write what the descriptor accepts at once, never
      waiting. Raises [Sys_error] once the queue has failed, which a closed
      client, more than {!output_limit} bytes unread or the process's
      {!process_output_limit} cause, shutting the descriptor down. *)

  val pending : t -> bool
  (** Whether output remains queued and the queue has not failed. *)

  val flush : t -> unit
  (** Write what the descriptor accepts now, never waiting. *)

  val wait : t -> float -> unit
  (** Wait up to this many seconds for the descriptor to be writable. *)

  val drain : t -> Deadline.t -> unit
  (** Write the queue until it is empty, has failed or the deadline passes. *)

  val close : t -> unit
  (** The connection has ended: discard, and uncharge, what was never written. *)
end

type spill
(** A writer for a bridge that never waits for its client: see {!spilling}. *)

val spilling : out_channel -> spill
(** Queue lines for the channel's descriptor, which is set nonblocking, and
    write them from a domain of its own as the client reads. A bridge uses it
    so that the thread relaying an authority's answers is never held by a
    client slow to read, which would stop it draining the authority's
    connection until the authority dropped it. A client that leaves more than
    {!output_limit} bytes unread, or whose end closes, fails the writer. *)

val spill_send : spill -> string -> unit
(** Queue one line, without waiting. Raises [Sys_error] once the writer has
    failed. Any domain may send. *)

val spill_close : spill -> seconds:float -> unit
(** Write what remains for up to [seconds], then stop the writer's domain and
    discard the rest. *)

val queued_output_bytes : unit -> int
(** The output now queued by every {!Output} of the process. *)

val with_process_output_limit : int -> (unit -> 'a) -> 'a
(** Run a regression under a smaller process-wide allowance than
    {!process_output_limit}, restoring it on every exit. *)
