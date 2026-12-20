(** What a check observed of a theory's file on disk, kept as the content
    digest of the text it read and the file's stamp rather than the source
    itself. A prepared edit thereby tells whether what it checked is still on
    disk without retaining any source, and without rereading a file whose
    stamp shows it unchanged. *)

type stamp
(** A file's device, inode, kind, size, and modification and change times
    when observed, and whether they had settled by then. *)

val settle_seconds : float
(** How long before an observation a file's change time must lie for its
    stamp to be trusted: 2 seconds, the coarsest timestamp granularity of the
    file systems in common use. *)

val stamp : observed:float -> Unix.stats -> stamp
(** The stamp of a file's status, read at or after the time [observed]
    ({!Unix.gettimeofday}). It is settled when the file's change time precedes
    [observed] by more than {!settle_seconds}: every later change to the file,
    including one restoring its modification time, then gives it a later
    change time, so a file whose status still matches the stamp holds the
    text observed after it. *)

val unchanged : stamp -> Unix.stats -> bool
(** Whether a file's current status shows it unchanged since the stamp: the
    stamp is settled and the status has the same device, inode, kind, size,
    and modification and change times. An unsettled stamp is never
    unchanged, so its file must be read again. *)

val same_status : Unix.stats -> Unix.stats -> bool
(** Whether two statuses show the same file at the same size and times,
    regardless of settling, as a reader confirms that a file did not change
    while it was read. *)

type t
(** A theory's file as a check read it: its content digest, or that it was
    unavailable, and its stamp before it was read, if it had one. *)

val theory : t -> Graded.Theory_name.t

val digest : t -> string option
(** The {!Workspace.digest} of the text read, or [None] when the theory could
    not be read. *)

val read : Workspace.t -> Graded.Theory_name.t -> (Graded.Source.t, string) result * t
(** Read a theory from disk ({!Workspace.read}), observing its stamp first. *)

val verify : ?read:(Graded.Theory_name.t -> (string, string) result) -> ?poll:(unit -> unit) -> Workspace.t -> t list -> t list
(** Refuse with {!Tool_failure.Failed} [commit.dependency_changed], naming the
    theory, unless every observation still holds on disk. A file whose
    status is {!unchanged} since its stamp, or a theory that was and still is
    without a file, is not read; any other is read with [read], by default the
    text {!Workspace.read} gives, and must have the digest observed, or still
    be unreadable. Returns the observations as verified now: the same
    digests with the stamps observed before reading, so that verifying the
    result again, as an application does under its lock after verifying
    beforehand, reads only the files changed or still settling since.
    [poll] is called before each file. *)
