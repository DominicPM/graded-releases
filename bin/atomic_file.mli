(** Writing a whole file so that a reader sees the old content or the new,
    never a part, and a killed process leaves nothing behind but, at worst,
    a temporary file of its own that the next run does not trip on. *)

val write : ?exclusive:bool -> string -> string -> unit
(** [write path text] replaces the file at [path] with [text]. The text is
    written to a temporary file in the same directory, flushed to disk and
    renamed over [path], and the directory is then flushed, so that a crash
    leaves either the previous file or the complete new one. A file that
    exists keeps its permission bits (a new one gets [0o644] less the
    umask), and a symbolic link at [path] is followed, so that its target is
    replaced and the link remains. The temporary file is removed whenever the
    write fails.

    With [exclusive] (default false) the file must not exist: the complete
    temporary file is linked to [path], which refuses a concurrent
    creation with [Unix_error (EEXIST, _, _)] and never exposes a partial
    file. Raises [Sys_error] or [Unix.Unix_error] when the file system
    refuses. *)
