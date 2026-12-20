(** The identity of the front end of the translation, generated at build time:
    the digest of the sources of {!Saved_model}, [Bitfield_getter] and
    [Constant_arithmetic]. A saved model records it, and is refused by a plugin
    whose front end differs. *)

(** The digest, in hexadecimal. *)
val value : string
