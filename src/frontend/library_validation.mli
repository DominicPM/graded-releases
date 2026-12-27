(** Validation of a checked library, without replaying its proofs. *)

val source_files : string -> string list
(** Physical [.grd] files beneath a root, in path order. Private dot entries
    and symbolic links are excluded. *)

type source_snapshot
(** Physical source names and content fingerprints captured before checking. *)

val snapshot_sources : string list -> source_snapshot
(** Capture the physical source inventory beneath roots, such as those of a
    library and the libraries a site spans with it, each source named by its
    path beneath its root; a path beneath several roots is the first's. This
    retains content fingerprints, not checked theories or a theorem cache.
    Each source is digested as it is read, a block at a time, and never held
    whole. *)

val refresh : source_snapshot -> source_snapshot
(** The inventory beneath the same roots now. A source whose device, inode,
    size, modification time and change time are those it had in the given
    inventory keeps its digest unread; any other is read again. An edit
    changes the change time, which no tool sets, so a source edited since
    is always read again. *)

val fingerprint : source_snapshot -> string
(** A stable BLAKE256 identity of the canonical roots, sorted relative source
    paths and their bytes. File timestamps, inode numbers and traversal timing
    do not contribute, so a fresh process can recapture and compare the same
    publication inventory. *)

val expected_sources : source_snapshot -> Theory_name.t list
(** The source names present when the snapshot was captured, in path order. *)

type consumed
(** The source text a check of a theory consumed, by its digest: all that
    {!source_changes} needs of a checked theory, which may be released. *)

val consumed : Theory_name.t -> Theory_document.checked -> consumed

val source_changes : source_snapshot -> consumed list -> string list
(** Diagnose added, removed or changed physical sources, and any actual checked
    source whose text differs from the initial inventory. Comparing checked text
    also detects a transient edit reverted before this call. Only sources
    whose identity changed are read again, as by {!refresh}. No proofs are
    run. *)

type report = { theories : int; theorems : int; warnings : string list; failures : string list }

type notation_usage
(** The library's notation declarations and the declarations its theories
    read, as {!check} requires of them: what a theory writes with notation
    and what it declares, without its source text or checked theory. Several
    domains may observe one usage at once. *)

val notation_usage : unit -> notation_usage

val observe_notation : notation_usage -> Theory_name.t -> Theory_document.checked -> unit
(** Record a checked theory's own notation declarations, each with its
    [notation.unused] warning rendered, and the declarations its commands
    read. The cost is linear in the notation the theory can see and in what
    its commands read. *)

val unused_notation : notation_usage -> expected:Theory_name.t list -> string list
(** The [notation.unused] warning of each observed declaration that no
    observed theory reads, by theory and position, as {!check} describes;
    none unless every expected source was observed, since whether notation
    is used is a property of the whole library. *)

type validation
(** A validation in progress. It retains what it has found, and the names
    validated, but no checked theory. Several domains may validate theories
    in one validation at once. *)

val start : unit -> validation

val validate : validation -> Theory_name.t -> Theory_document.checked -> unit
(** Apply {!check}'s per-theory requirements to one theory, so that a closure
    too large to hold in memory can be validated as it is published. What is
    kept of the theory for the library-wide notation requirement is its own
    notation declarations, each with its warning already rendered, and the
    declarations its commands read: no source text or checked theory.
    Validating a theory again under the same name replaces what was found
    of it. *)

val finish : validation -> expected:Theory_name.t list -> report
(** The findings so far, with {!check}'s requirement that every expected source
    was validated under its own name, and, once every expected source has
    been, its notation requirement. Each theory's findings are in the order
    found, and the theories in name order, however they were validated. *)

val check : ?on_progress:(int -> Theory_name.t -> unit) -> expected:Theory_name.t list ->
  (Theory_name.t * Theory_document.checked) list -> report
(** Require every checked entry's name to match both its source document and
    theory, every expected source to have been checked, no error diagnostics, and every theorem's displayed statement to
    read back to itself. Warnings, including missing documentation, are reported
    separately and information diagnostics remain advice.

    A warning, [notation.unused], names each notation declaration that no
    validated theory reads, at the declaration: "notation N declared in
    theory T is used by no theory". A declaration is used where a command of
    any validated theory reads a literal of it, in a statement, definition,
    proof, instantiation or the expansion of another notation, by any of
    its spellings, and wherever the notation is active, through its
    theory's namespace, an open or an included bundle. Each overload of a
    symbol is a declaration of its own, used only where elaboration chose it.
    A declaration's literals within its own text are no use of it, and
    documentation is never read for notation. Declarations are identified
    by their origin, so a copy that an interpretation makes of a bundle's
    notation uses the bundle's declaration. Only what a source reads is
    required to be used: a declaration for output only, a [syntax]
    production or pattern, and notation without a source declaration are
    not reported. Since the requirement is a property of the whole library,
    it is applied only when every expected source was validated.

    The same checked snapshots can then be published as documentation.
    [on_progress] runs before each theory, with its one-based position and name. *)
