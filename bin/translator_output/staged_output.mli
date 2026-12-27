(** Generated files replaced together. A staged file is written in full at
    once, to a temporary file beside its destination, and no destination
    changes until {!commit}. A run that fails before then leaves every
    earlier output as it was, and a file is never left half written. *)

type t

val create : unit -> t

val write : t -> string -> string -> unit
(** [write output path text] stages [text] as the contents of [path], whose
    directory must exist. Raises [Sys_error] if the temporary file cannot be
    written in full. *)

val remove : t -> string -> unit
(** Stage the removal of a file, which need not exist. *)

val commit : t -> unit
(** Rename each temporary file over its destination and make the staged
    removals, in the order they were staged. *)

val abandon : t -> unit
(** Delete the temporary files of every change not yet committed. *)
