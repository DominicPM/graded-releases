(** Diagnostics as the research tools report them, in one structured form
    located in the agent's own text.

    Research checks an agent's text inside source it never wrote: a
    declaration within a scratch theory, proof commands within a proof
    block. A diagnostic found there is relocated onto the argument the agent
    supplied, at a zero-based line and UTF-16 character of that argument's
    text, so that no position refers to text the agent did not write and no
    synthetic URI appears. A diagnostic in a workspace file is located in
    that file by its URI. *)

type input = {
  argument : string;  (** The tool argument that carried the text, such as [commands]. *)
  before : string;  (** What the check places before the agent's text. *)
  text : string;  (** The agent's own text. *)
  after : string;  (** What the check places after it. *)
}

val input : input -> Graded.Source.t
(** The source of [before ^ text ^ after], whose ranges {!render} relocates
    onto [argument]'s [text]. *)

val agent_text : string -> string -> input
(** [agent_text argument text] is the input of [text] alone. *)

val generated : string -> input
(** Text the service wrote itself, as when it composes a helper's proof into
    a branch: a diagnostic in it has no location, since none of the text is
    the agent's. *)

val location : Graded.Source.range -> Graded_wire.Json.t option
(** Where a range is, as the research tools report a place: [{argument,
    range}] in the agent's own text, [{uri, range}] in a workspace file, and
    [None] in text the service wrote itself or in any other source. A range
    is as {!render} gives it. *)

val render : Graded.Diagnostic.t -> Graded_wire.Json.t
(** [{code, message, exhausted?, location?, goals?, fixes?, related}]: the
    diagnostic's code; its message with any expected and actual values and
    explanation; [exhausted: true] when checking ran out of a budget before it
    decided ({!Graded.Diagnostic.t.exhausted}), so that the failure is no
    verdict on the text, and nothing otherwise; where
    it is, as [{argument, range}] in the agent's text or [{uri, range}] in a
    workspace file, absent when it is in neither; the remaining goals of a
    failed proof, each [{variables?, assumptions?, conclusion}], with at
    most 50 variables and 50 assumptions, the last introduced, and, for a goal
    with more, [omittedVariables] or [omittedAssumptions] counting those left
    out and an [inspect] note pointing to [graded_inspect]; the
    checker's suggested fixes, each [{title, files}] with each file or
    argument the fix edits named once, as [{uri, edits}] or
    [{argument, edits}], and each edit [{range, newText}], leaving out a fix with an
    edit in neither the agent's text nor a workspace file; and the
    related locations, each [{location?, message}]. A range is
    [{start, end}] of zero-based [{line, character}] positions, characters
    counted in UTF-16 code units. *)

val combined_fixes : Graded.Diagnostic.t list -> Graded_wire.Json.t list * int
(** [combined_fixes diagnostics] is the first suggested fix of each diagnostic
    merged into one set of edits per file or argument, as [{uri, edits}] or
    [{argument, edits}] with each edit [{range, newText}] as {!render} gives
    it, ordered by position, and the number of fixes left out because an edit
    of theirs repeats or overlaps one of an earlier fix. A fix is taken whole
    or not at all, so that each set applies in one pass to the text it names.
    A diagnostic with no suggestion, or whose fix has an edit in neither the
    agent's text nor a workspace file, contributes nothing. *)

val place : Graded.Diagnostic.t -> string option
(** Where the diagnostic is, as [commands:2:5] with one-based line and column,
    and [None] when it is in neither the agent's text nor a workspace file. *)

val text : Graded.Diagnostic.t -> string
(** The diagnostic as one line of text, its place first when it has one, as
    [commands:2:5: message], with one-based line and column. *)

val misreading : Graded.Diagnostic.t -> bool
(** Whether the warning says that a name was read as a variable where a
    constant, type or locale that no import makes visible was likely meant:
    [term.hidden_constant], [term.locale_name] or [type.hidden_type]. *)

val misreadings_first : Graded.Diagnostic.t list -> Graded.Diagnostic.t list
(** The warnings in their order, but the {!misreading}s first: a statement
    with a misread name is more general than
    intended, and its proof may search long before it fails, so those
    warnings say first why a check is slow. *)
