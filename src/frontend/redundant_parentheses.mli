(** Hints that a command writes grouping parentheses its mathematics reads
    the same without: parentheses are reported redundant only when removing
    them leaves a reading that a mathematician gets right without knowing
    the precedence table of the notation in scope ({!Parentheses}). Those
    that separate a relation serving as an operand of another relation,
    delimit an infix or applied operand of a prefix operator, close a
    binder's body before text that follows it, or separate different
    operators at one precedence or of different families, which have no
    conventional relative precedence, are never hinted. *)

val written : Parser.occurrence -> bool
(** Whether an occurrence is a fragment written with grouping parentheses
    ({!Parser.Parentheses}), which a checker of commands turns into hints and
    does not keep. *)

val hints : Parser.occurrence list -> Diagnostic.t list
(** A [syntax.redundant_parentheses] hint, of information severity, at each
    pair of grouping parentheses, [(t)] written for the term or type [t], of
    the fragments among the occurrences, that {!Parentheses.find} finds the
    fragment reads the same without, for its grammar and its reader alike:
    the fragment with the pair removed is read again whole, in the scope
    and syntax it was read in, and must be the same syntax, and so
    elaborate to the same term or type, and end
    where it did within its command, as every syntax that handed its text
    over reads it: a structured proof's must have the same steps
    ({!Proof_text.same_steps}). Parentheses that are themselves
    syntax, those of an ascription [(x : T)], a tuple [(a, b)], the unit
    [()], an operator section [(· ⊕ b)] or [(⊕)], a typed binder or an
    explicit form, are never groups, so never hinted. The hint lies on the
    pair and what it encloses, names the enclosed text, blanks collapsed,
    where it is short, and suggests the removal as its fix. A fragment read
    more than once, as a method's arguments are, is considered once, and
    the pairs of one fragment are considered outermost first, each hinted
    only if it is redundant alone and, with the pairs hinted before it in
    that fragment, together, so that its hints can be applied one by one or
    all at once. At most {!attempts} readings of one call are made,
    whether or not they find a hint, so that hints cost a bounded number of
    readings of what a command writes. *)

val attempts : int
(** How many readings {!hints} makes at most: 256. *)
