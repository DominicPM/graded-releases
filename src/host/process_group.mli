(** Process groups for subprocesses owned by the host. *)
val spawn : string -> string array -> Unix.file_descr -> Unix.file_descr -> Unix.file_descr -> int
(** Start the program with the given standard input, output and error in a new
    process group whose identifier is the returned child process identifier.
    The child starts with every signal at its default action and none
    blocked, whatever this process ignores or the calling thread blocks. *)

val kill : int -> unit
(** Send SIGKILL to the child's process group. Descendants that deliberately
    leave the group are outside this ownership boundary. Kill the group
    before reaping the child: once the child is reaped and the group empty,
    its identifier may be reused. *)

val exited : int -> bool
(** Whether the child has exited, without reaping it, so that its group can
    still be killed safely. *)

val processor_time : int -> float
(** Seconds of processor time, user and system, used by the live members of
    the child's process group, including the descendants each member has
    reaped. An exited member is uncounted until a member of the group reaps
    it, and for good when a process outside the group does, so the sum need
    not grow monotonically. Raises [Unix.Unix_error] with
    [ENOSYS] on a platform other than macOS and Linux. *)
