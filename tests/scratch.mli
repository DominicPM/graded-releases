(** Private scratch directories for the tests and the programs that help
    them. Each is created in one step, so that two processes can never be
    given the same directory, and readable by its owner alone. Unlike
    {!Check}, this module adds no verdict to the executable that links it. *)

(** [remove path] removes the file or directory tree at [path], unlinking
    symbolic links rather than following them; a missing [path] is no
    error. *)
val remove : string -> unit

(** [directory prefix] is a fresh private directory, its real path, whose
    name starts with [prefix]; it and everything in it is removed when the
    executable exits. *)
val directory : string -> string

(** [within prefix f] applies [f] to a fresh private directory, its real
    path, whose name starts with [prefix], and removes the directory when [f]
    returns or raises. *)
val within : string -> (string -> 'a) -> 'a
