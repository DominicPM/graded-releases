(** Carrying the ranges a check recorded in one version of a document to
    the next version, command by command.

    A check that reuses the results of commands of a previous check
    ({!Theory_document.check}) relocates every range those results hold.
    Each reused command contributes a {!move}: where it was, and where a
    range within it now lies. *)

type move
(** Where a command of the previous version was, by its extent with its
    documentation and pragmas, and where a range lying within it now lies. *)

val moved : was:Source.range -> now:Source.range -> move
(** The move of a command whose text is unchanged, from its extent [was] in
    the previous version to its extent [now] in the current one: every range
    within it shifts by the distance between their starts. *)

val around : was:Source.range -> now:Source.range -> edited:Source.range -> move
(** The move of a command edited only within [edited], a range of the
    previous version within [was]: an offset up to the start of [edited]
    shifts with the command's start, one from its end shifts with the
    command's end, and one strictly inside it has no place in the current
    version, nor has a range that starts or ends there. A range enclosing
    all of [edited] moves to the corresponding range around its
    replacement. *)

val relocation : Source.t -> move list -> Source.range -> Source.range
(** [relocation previous moves], given the moves in source order, relocates
    a range of the source [previous] by the move of the command it lies in,
    and leaves a range of any other source unchanged. A range of [previous]
    before every move, extending past the end of the command it starts in,
    or with no place in the current version, is refused with
    [Invalid_argument]. *)
