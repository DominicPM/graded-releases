(** The golden outputs of the Sail translator, as the tests of [tests/sail]
    read them.

    Each fragment [NAME.sail] of [bin/sail_to_graded/test] has its whole
    translation in [NAME.expected]: a sequence of files, each after a line
    [=== PATH], under the theory prefix {!prefix}. A refusal fragment's
    output ends with [=== left out] and its reasons. *)

(** The directory of the goldens, relative to the running test. *)
val directory : string

(** The theory prefix of the goldens' theories, [Test.Sail]. *)
val prefix : string

(** The names of the goldens, [NAME] for each [NAME.expected], sorted. *)
val names : unit -> string list

(** The Graded theories of a golden, by path below the prefix, with their
    text; [None] for a summary that shows no whole source: an output
    compared by its numbers of lines, or by its files' wiring lines. *)
val sources : string -> (string * string) list option
