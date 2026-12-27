(** What an importer can observe of a checked theory, as one digest.

    A theory's importers read it only through what its image records
    ({!Theory.write_image}): installing a theory from its image must be
    indistinguishable, to every importer, from checking it from source. Its
    interface digest is therefore taken of that same record, written
    canonically ({!Image_codec.digest_writer}): its scope and exports, the
    registrations it made in order (simplification, reasoning, notation,
    instances and the rest), its facts, definitions, bundles, macros,
    locales, interpretations, documentation, and, through the kernel, every
    theorem it records by its statement, grade and the fingerprints of what
    it used, and every declaration it makes, hidden support included, by its
    fingerprint. Two checks with equal digests give their importers the same
    theory, short of a collision of BLAKE2, so an importer checked against
    one gives the result it would against the other.

    Ranges in the theory's own source, and in its imports' sources, are
    recorded relative to the command they lie in ({!Command_anchors}),
    anchored by the text of that command up to its proofs, so that an edit
    inside a proof, or one that moves later commands as a whole, leaves the
    digest unchanged. *)

val anchors : Theory_syntax.t -> Command_anchors.t
(** The anchors of a parsed source: each command, from its documentation to
    its stop, keyed by the digest of its text up to its first proof and its
    ordinal among commands with the same such text, whose body is its
    proofs. *)

val source_anchors : Source.t -> Command_anchors.t option
(** The anchors of a source as {!Theory_syntax.parse} reads it, or [None]
    when it does not parse. A source's anchors are remembered by its
    snapshot ({!Source.identity}), so a source anchored again is not parsed
    again. *)

val anchored_sources : (Source.t -> Theory_name.t option) -> Source.t -> (Theory_name.t * Command_anchors.t) option
(** The theory names a function gives sources, with each source's anchors,
    as an image writer resolves an import closure's sources. *)

val anchored_theories : (Theory_name.t -> Source.t option) -> Theory_name.t -> (Source.t * Command_anchors.t) option
(** The sources a function gives theory names, with their anchors, as an
    image reader resolves them. *)

val digest : imported:(Source.t -> Theory_name.t option) -> Theory_document.checked -> string option
(** The interface digest of a checked theory, whose import closure's sources
    [imported] names, or [None] when its image could not record it whole,
    such as a theory that ends inside a locale: such a theory has no digest,
    and is never taken to be unchanged. *)

val deferred : imported:(Source.t -> Theory_name.t option) -> Theory_document.checked -> string option Deferred.t
(** {!digest}, taken when first forced, holding meanwhile only the theory,
    the signature its imports joined, its source and its commands' anchors,
    not the checked document. *)
