(** The equations that the exports without term codecs were generated for,
    from the [NAME.equations] file checked in beside each. *)

val tables : (string * (string * string) list) list
(** Each such export by the name of its module, uncapitalised, with the
    qualified name of each constant it reaches and the BLAKE2b-256 digest of
    that constant's own equations then. An export generated before it recorded
    them has no entry. *)
