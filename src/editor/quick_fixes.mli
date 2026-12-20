(** Quick fixes for a diagnostic, derived by the editor layer from the
    diagnostic's code and from the names in scope where it lies.
    A fix is a textual edit for the author to review; it certifies nothing. *)

val suggestions : ?control:Graded.Search_control.t -> Queries.t option -> Graded.Diagnostic.t ->
  Graded.Diagnostic.suggestion list
(** [suggestions view diagnostic] returns the checker's own suggestions, then:
    for the codes [fact.unknown], [proof.unknown_method] and [locale.unknown],
    replacements of the written name, which such a message ends with, by the
    nearest names in scope at the diagnostic; for variables of a failed
    command whose spelling nearly matches a constant, replacements by that
    constant; and for [proof.missing_qed] and [theory.missing_end], the
    insertion of the missing [qed] or theory [end] where the parser expected
    it. [view] must be the checked view
    of the diagnostic's source; without it only the parser fixes apply.
    [control] governs any replay of proof observations the names in scope
    are read from, as {!Queries.context} describes.

    Nearness is that of {!Graded.Text.nearest}: edit distance at most a third
    of the written length in characters (at least one), ties broken by name, and at most three names per written name, so the
    result is deterministic and bounded. Names are offered as they would be
    written at that position, shortened where the scope allows. *)
