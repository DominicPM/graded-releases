(** Library theories loaded over a caller-owned foundation, for the tests
    that need them.

    The supplied text is always checked from source. These fixtures load
    library imports from trusted theory images
    ({!Graded.Theory_image}), as the editor and the research engine do, and
    check from source what has no image, then record its image. The images
    come from the store that [GRADED_TEST_IMAGES] names, else from the
    [images] directory of the library's default artefact store
    ({!Graded.Theory_image.default_cache}); an empty [GRADED_TEST_IMAGES]
    checks every import from source. A test process only adds images to the
    store, never removing one, so it may share an engine's store. *)

open Graded

(** The physical, public [.grd] files beneath a root, in path order; hidden
    entries and symbolic links are excluded as in workspace discovery. *)
val source_files : string -> string list

(** The fixture's verifier for tests that create a library loader themselves. *)
val verifier : unit -> Theory_loader.verifier option

(** [load_text foundation name text] checks the theory [name], given by
    [text], with the sources of the repository's libraries as its imports,
    each read from the library that owns it ({!Repository_libraries}). *)
val load_text : Theory.t -> string -> string -> Theory_loader.entry

val load_with : ?on_steps:(int -> unit) -> Theory.t -> string -> string -> Theory_loader.t * Theory_loader.entry
(** The checked entry with its actual loader, for consumers that immediately
    capture checked-source provenance, with the imports loaded from images
    where they have them. The theory itself is always checked from its text.
    Sources must not be reopened to recover that identity; the returned
    loader is owned by this test invocation. [on_steps] receives the search
    steps of each theory checked, as {!Graded.Theory_loader.load} reports
    them; the theory itself, published after its imports, is the last. *)

(** [load_export foundation name text] loads the theory as {!load_with} does
    and returns it with every theory the load checked, itself included: the
    declaring contexts the export command gives code generation. *)
val load_export : Theory.t -> string -> string -> Theory.t * Theory.t list

(** The named library theories, then the prelude, which a theory importing
    them would import without naming; none when the list is empty. *)
val load_all : Theory.t -> string list -> Theory.t list

(** One library theory. *)
val load : Theory.t -> string -> Theory.t
