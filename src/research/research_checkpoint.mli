(** Durable checkpoint files: replayable recipes that name their sources by
    content digest, never copying source text or kernel objects. *)

val limit : int
(** The largest checkpoint written or read: 16 MiB. Checkpoints also share
    the JSON parser's 100,000-value and nesting limits on save and restore. *)

val save : Workspace.t -> Graded_wire.Json.t -> Graded_wire.Json.t
(** Write a recipe to a new private file in the workspace's
    {!Workspace.state_directory} [checkpoints], synchronise the file and the
    directories that contain it, and return its receipt:
    [status], [checkpointPath] and [bytes]. A caller never chooses the path,
    so no file is overwritten. Rejects a recipe that would not fit the
    restore parser's limits before creating a file. *)

val read : string -> Graded_wire.Json.t
(** Read the recipe at an absolute path naming a regular file within the
    limit. Raises [Invalid_argument] for any other path or for invalid JSON,
    and {!Graded.Refusal.Refused} when the file changes while it is read. *)

val collect : Workspace.t -> older_than_days:int -> int
(** Explicitly remove generated, regular checkpoint files owned by this user
    and older than the positive number of days. No automatic expiry: callers
    choose the retention period before invoking this destructive operation. *)
