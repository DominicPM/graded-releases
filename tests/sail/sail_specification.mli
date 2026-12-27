(** The record of the Arm specification's agreement with its translation.

    [Language.AArch64.Specification] is the output of the Sail translator on
    the pinned Arm model, never hand-written source. [make sail-arm-record]
    translates the model, checks that the committed theories are exactly the
    translation ([make sail-arm-check]), and only then records, in the file
    {!manifest}, the digest of every translator file that the translation
    reads and of every generated theory. Against that record, a translator
    change that no full translation has been checked against, and an edit of
    a generated theory, are each a disagreement with the repository, which
    [test_sail_specification] reports by file. *)

(** The record, [bin/sail_to_graded/arm/specification.tsv], relative to the
    repository root. *)
val manifest : string

(** The record that the repository at [root] has now: a comment, then one
    row [translator PATH MD5] for each file of the translator that the Arm
    translation reads, and one row [theory PATH MD5] for each theory of the
    specification, with paths relative to [root], in sorted order. The
    translator's files are its sources, build files and binding table, the
    drivers [toolchain.sh], [survey.sh] and [survey-output.sh], the Arm
    tables of [bin/sail_to_graded/arm] other than the record itself, and the
    feature table of [bin/arm_to_graded/aarchmrs]. The specification is
    read from the root of the repository library that owns it
    ({!Repository_libraries}). *)
val text : root:string -> string

(** The rows of a record, without its comments, by kind and path. *)
val rows : string -> ((string * string) * string) list
