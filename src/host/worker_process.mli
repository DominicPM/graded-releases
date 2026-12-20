(** Owned extension processes with bounded, framed I/O. Both output streams
    are drained while requests are being written, so a verbose worker cannot
    deadlock the host. Closing always terminates and reaps the child, killing
    it if it has not exited within the caller's grace period. *)
type t

exception Error of string

exception Cancelled

val start : program:string -> arguments:string list -> t
(** Execute an argv vector directly, without a shell, in a process group of
    its own. The process receives a private stdin/stdout protocol connection
    and a separate diagnostic stream. Frames and pending output are each
    limited to 2 MiB. A program that cannot be started, or a lack of
    descriptors or processes, is reported as {!Error}. *)

val close : ?grace:float -> t -> unit
(** Close the connection, wait at most [grace] seconds (default none) for the
    child to exit, then kill its process group, so that processes it started
    do not outlive it; the child is always reaped. Closing again has no
    effect. *)

val status : t -> Unix.process_status option
(** The child's exit status once closing has reaped it. *)

val log : t -> string
(** The most recent 64 KiB of diagnostic output, with an explicit truncation
    marker when earlier output has been discarded. *)

val mark : t -> int
(** The number of diagnostic bytes received so far, for {!annotate}. *)

val annotate : ?wait:float -> t -> since:int -> string -> string
(** Append to a message the diagnostic output received after [since], first
    reading output already written (waiting at most [wait] seconds, default
    none, while the stream stays open). At most the final 4 KiB are included,
    with an omission marker; invalid UTF-8 is replaced. Without output the
    message is unchanged. *)

val send : ?cancelled:(unit -> bool) -> deadline:Deadline.t -> t -> Graded_wire.Json.t -> unit
(** A worker that has closed its input or exited makes the write fail with
    [EPIPE], reported as {!Error} with its final diagnostic output. The embedding process must ignore [SIGPIPE]
    (for example with [Sys.set_signal Sys.sigpipe Sys.Signal_ignore]) before
    starting workers; otherwise the operating system terminates it instead. *)

val receive : ?cancelled:(unit -> bool) -> deadline:Deadline.t -> t -> Graded_wire.Json.t
(** Deadlines are on the monotonic clock ({!Deadline}). Cancellation is checked at least every
    50 ms while waiting for I/O. At most 2 MiB of undelivered frames are queued;
    exceeding a limit or deadline closes the connection and kills the worker.
    A worker that exits reports {!Error} with its final diagnostic output,
    which includes the OCaml runtime's report of an uncaught exception. *)
