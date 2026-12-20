(** Filesystem entries examined and removed without following symbolic
    links. *)

val exists : string -> bool
(** Whether a filesystem entry exists, including a dangling symbolic link. *)

val remove : string -> unit
(** Remove an entry: a directory with everything beneath it, entry by entry,
    and anything else, a symbolic link included, by unlinking it, so that
    nothing a link points to is removed. Raises [Unix.Unix_error] or
    [Sys_error] at the first entry that cannot be read or removed. *)
