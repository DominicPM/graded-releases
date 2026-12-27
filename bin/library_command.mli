(** Libraries from library stores ({!Graded_editor.Library_store}).

    [graded_cli fetch] fetches every library that the library at [--root]
    requires, directly or not, from the library stores that [--store] and
    the configuration directory's [graded/library-stores] name: at the
    digests its [library.lock] pins or, without a lock or with [--update],
    at the digests the stores record for the release the library pins, else
    for this prover's release. A store is a directory or an HTTP(S) server
    serving one. Each library's pack, signed by a builder this machine
    trusts, is copied into the store of theory images first: from a store's
    directory of published packs ({!Graded.Theory_image.install_pack}), or
    under its key from a served store or the remote cache that
    [--remote-cache] names ({!Graded.Theory_image.fetch_remote}), sought in
    the library's own store, the other stores, then the remote cache. With
    [--cold] no pack is read, and the theories are checked from source as
    loads need them. Then each library's sources, checked against their
    digests, are written into [.graded/libraries] beneath the root, which
    the library path searches, and the lock is written.

    [graded_cli library publish --to DIRECTORY] publishes the sources of
    the library at [--root] into a library store as its release for this
    prover, or for the release its manifest pins.

    [graded_cli library changes BEFORE AFTER] prints, as Markdown, what the
    later of two versions of a library removed or restated of what the
    earlier exports ({!Graded_editor.Library_changes}). Each version is a
    library's root, or [NAME@RELEASE] or [NAME@DIGEST] in a library store
    that [--store] or the configuration directory names. *)

val fetch_synopsis : string
(** Usage for [graded_cli fetch]. *)

val synopsis : string
(** Usage for [graded_cli library]. *)

val run : unit -> int
(** Run [fetch] or [library], as the command line names it. Returns zero
    on success. A dependency that is missing, mismatched or untrusted
    raises {!Graded.Refusal.Refused} with a sentence naming it and the
    remedy. *)
