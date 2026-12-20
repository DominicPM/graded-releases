(** Translates one golden fragment and prints what the translator wrote.

    [run_fragment PLUGIN FRAGMENT] runs [sail] with the translator plugin
    [PLUGIN] on [prelude.sail] and [FRAGMENT.sail] in the current directory,
    under the test-only theory prefix [Test.Sail], into a fresh temporary
    directory, with the Arm model's curated names ([../arm/names.tsv]), the
    fragments' docstrings ([docs.tsv]) and the features they test
    ([features.tsv]), so that a fragment is named and documented as the
    full model is. It then prints every file written there, in sorted order, each
    after a line [=== NAME], so that the whole output of a run is one text
    that a golden file can be compared with. The temporary directory is
    removed afterwards.

    [run_fragment --slice ROOTS PLUGIN FRAGMENT] translates only the slice of
    the fragment that the comma-separated functions [ROOTS] reach, as a
    lane's slice of the full model is translated.

    [run_fragment --register-groups TABLE PLUGIN FRAGMENT] divides the machine
    state into the groups of the table.

    [run_fragment --allocation-budget WORDS PLUGIN FRAGMENT] translates the
    fragment under the OCaml runtime's allocation statistics, added to the
    [OCAMLRUNPARAM] it is itself run under, and fails
    unless [sail] allocated at most [WORDS] words, a measure of the
    translator's work that, unlike its time, does not depend on the load
    of the machine. It prints each file written by its number of lines,
    for a fragment too long to compare whole.

    It exits with the status of [sail] when that is not zero, after copying
    [sail]'s diagnostics to standard error, so a fragment that no longer type
    checks fails its test rather than producing an empty golden output. *)
