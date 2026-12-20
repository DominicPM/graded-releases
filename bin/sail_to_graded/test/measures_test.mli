(** Checks that the translator's copy of the Arm model's termination
    measures, the file named by its argument, is the pinned model's own
    [src/termination_measures.sail], with its note of provenance first and
    its one [$iftarget coq] also naming the Graded target, so that Sail
    reads the measures for a Graded run as it does for a Coq one and no
    measure of the copy is written by hand. It prints the copy's digest
    and exits with status 1 when the copy has drifted. *)
