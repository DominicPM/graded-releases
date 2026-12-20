(** Checks the word splitter of {!Naming} on names whose words are easy to
    get wrong: versions such as [PMUv3p5] and [Debugv8p9], which start a
    word; ordinary names such as [rev16] and [prev2], which look like
    versions but are not; Arm's mixed-case acronyms; and runs of capitals.
    It checks the constructors formed from those words as well, such as
    [Irq], [PcAlignment] and [SError]. It prints each name split or formed
    wrongly and exits with status 1 if there is one. *)
