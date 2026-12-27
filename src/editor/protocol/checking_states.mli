(** The build-time generator of the server's checking states. Given the
    editor protocol's schema, an implementation path and an interface path,
    it writes there an OCaml module with a polymorphic variant type for each
    of the schema's state definitions and the function naming each state as
    the schema spells it, so that the server and the extension, which reads
    the same schema, spell each state alike. It exports nothing. *)
