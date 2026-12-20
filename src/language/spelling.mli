(** Near misses between written names, measured in code points, so that a
    Greek letter or a subscript digit counts as one character, as a reader
    sees it, rather than as the bytes that encode it. *)

val length : ?poll:(unit -> unit) -> string -> int
(** The number of code points of a UTF-8 text, charging the work budget and
    calling [poll] while decoding. *)

val distance : ?poll:(unit -> unit) -> string -> string -> int
(** The edit distance with adjacent transpositions (optimal string
    alignment): insertions, deletions, substitutions and swaps of
    neighbouring code points each cost one, so [truht] is one edit from
    [truth]. Space is linear in the input lengths. Traversal charges the work
    budget and calls [poll], which may raise to cancel the operation. *)

val nearest : ?poll:(unit -> unit) -> string -> string list -> string list
(** The candidates within a third of the written name's length (and at least
    one edit) of it, nearest first, then in alphabetical order, at most
    three of them. The written name itself is never among them. Suggestions
    are best effort: names longer than 1024 bytes are omitted and one search
    visits at most 100000 characters or distance cells, measuring the
    candidates nearest the name in length first. The work budget and
    [poll] remain active within that independent allowance. *)
