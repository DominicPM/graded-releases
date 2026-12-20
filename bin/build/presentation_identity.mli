(** The identity of what decides a theory's pages as the documentation site
    caches them ({!Graded_presentation.Fragment_cache}): a digest of the
    presentation, the editor's printing, the front end's and the kernel's
    identities, the wire and text modules, and the versions of the compiler,
    Cmarkit and Uucp. Unlike a digest of the executable, it is the same
    across rebuilds that change none of them, so those keep the cached
    pages. *)

val digest : string
(** The hexadecimal digest. *)
