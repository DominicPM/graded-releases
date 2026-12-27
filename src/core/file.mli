(** File-system helpers shared by the executables and the site generator. *)

val make_directory : string -> unit
(** Create a directory with permissions [0o755], and any missing ancestors.
    Several domains or processes may create the same directory at once: a
    directory that another writer created between the check and the creation
    is not a failure. Raise [Sys_error] when something other than a directory
    is already at the path or at one of its ancestors. *)

val remove_tree : string -> unit
(** Remove the file or directory at the path, with everything beneath it,
    as far as permissions allow, passing over what cannot be removed. A
    symbolic link is removed, never followed. *)
