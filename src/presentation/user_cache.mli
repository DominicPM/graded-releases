(** The user's own caches of what writing a site produces, kept between
    runs. What such a cache holds is published as it stands, so whoever can
    write it can write the pages: each is a private directory of its own. *)

val directory : string -> string option
(** [directory name] is the cache [graded/name] under [$XDG_CACHE_HOME]
    when that is an absolute path, otherwise under [~/Library/Caches] where
    that directory exists, as on macOS, and [~/.cache] elsewhere. [None]
    when neither variable gives an absolute path. *)

val private_directory : what:string -> string -> (unit, string) result
(** Make the directory with mode [0o700] if it is absent, and each absent
    ancestor with that mode too, and accept it only if it is a directory of
    its own (a symbolic link is refused) that this user owns and that
    neither its group nor other users may read or write. What a
    cache holds is published, and its names reveal what is being written, so
    a directory open to reading is refused as one open to writing is. The
    error names the directory and says, of [what], such as ["the TikZ
    cache"], which it is not. Raise [Unix.Unix_error] when the directory can
    be neither made nor examined. *)
