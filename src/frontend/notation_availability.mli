(** Hints that a command names a constant where notation in scope would
    write the same term, writes a term with notation where other notation in
    scope writes more of it, or writes a lambda that notation in scope would
    write as an operator section: the source is read as the printer would
    display it. *)

val written : Parser.occurrence -> bool
(** Whether an occurrence is an application written with its constant's name
    ({!Parser.Application}), a term written with notation another might
    write more of ({!Parser.Notated}), a lambda written with its binder
    alone ({!Parser.Lambda}) or a constant written with a qualified name
    ({!Parser.Qualified}), which a checker of commands turns into hints and
    does not keep. *)

val hints : Parser.occurrence list -> Diagnostic.t list
(** A [notation.available] hint, of information severity, at each written
    application among the occurrences that {!Printer.available_notation} finds
    a notation for in the scope it was read in, naming the notation and the
    display to write instead, and at each written lambda that
    {!Printer.available_section} displays as an operator section, naming the
    section and the lambda as written, when it is short, blanks collapsed, and
    at each term written with a notation ({!Parser.Notated}) that
    {!Printer.available_notation} displays with another notation, which writes
    more of its constants ({!Mixfix.template_constants}), naming both
    notations, with the display in the term's place as the hint's fix; and a
    [name.shorter] hint at each constant written with a qualified name that a
    shorter spelling writes, the shortest that the scope resolves to the same
    constant and that is no literal of the notation in scope, with that
    spelling as its fix. The display is hinted only where it reads in the
    term's place as the term: the source it was read from, with the display
    written in place of the term's own text, within any parentheses around it,
    is read again whole, as it was read, and the display must read there, in
    every place the reading reads it, as the term the written one elaborated
    to. A term abbreviation the source wrote, as [?x] or [...], the display
    writes as well ({!Parser.written}), not the value it stands for. Where
    only the display parenthesised so reads, that is what the hint
    names, and where the term's text is itself parenthesised, one group whose
    first parenthesis its last closes, the display keeps those parentheses, so
    that a hint changes notation only and the parenthesis hints decide whether
    the grouping is needed; a section is already parenthesised. So notation
    the position cannot use, being hidden there or in a bundle not included,
    is never hinted, nor is a display the rest of the source reads otherwise,
    as it may where a binder's type was fixed only by the constant's name. A
    section is also displayed and read back on its own first, so a lambda
    whose section leaves a type undetermined there, as that of
    [λx. x ≤ (0 : ℕ)] does, the display typing its binder instead, carries no
    hint. The hint lies on the text it replaces, a lambda's parentheses
    included. A term read more than once, as a method's arguments are, and the
    shorter applications of one spine are considered once, the widest first; a
    term within a hinted one is not hinted again, since the display of the
    wider already writes it, so a lambda that is hinted as a section hides the
    applications within it, which the section writes with their notation. A
    constant's own defining equations name it as the definition's variable,
    not as the constant, so they are never hinted. At most {!attempts} terms
    of one call are displayed, whether or not they are hinted, and each
    display is read in place at most twice, so that hints cost no more than a
    bounded number of displays and readings of what a command writes. A lambda
    is displayed only where {!Printer.prints_as_section} finds the shape of a
    section, which costs no display, and a lambda that is not displayed is not
    counted. *)

val attempts : int
(** How many written applications and lambdas {!hints} displays at most: 256. *)
