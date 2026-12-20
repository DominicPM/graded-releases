(** Type inference over the alternatives of a reading: trials are transactional
    so a failed reading leaves no trace, the readings of an ambiguous phrase
    are compared, and a chosen preterm is built into a term by the kernel's
    checked constructors. Internal to {!Parser}. *)

open Kernel
open Parse_session

val snapshot : session -> state -> snapshot
(** Everything inference has changed so far, to be put back if this reading fails. *)

val restore : session -> state -> snapshot -> unit
(** Return inference to a state taken by {!snapshot}. *)

val most_specific : Source.range -> Diagnostic.t list -> Diagnostic.t
(** Of the failures of several readings, the one that says most: a
    diagnostic with a specific code before the generic one, then the
    narrowest range, which is the deepest subterm. Sorting the distinct
    failures first makes the choice independent of the order the readings
    were tried in; the others are kept as causes. *)

val failures_of : Source.range -> exn -> Diagnostic.t list option
(** The failures an elaboration ended with, as {!Unreadable} lists them. *)

val elaborate_term : session -> ?expected:pretype *           (preterm -> unit) -> state -> Math_syntax.term -> preterm
(** Elaborating an abstraction extends only its body’s lexical environment.
    Translations never pass through source strings or unchecked kernel terms.
    With [expected], a type and the check [accept] that a value has it, a
    choice at the root is settled by [accept], and the head of the term's
    application spine tries it before any argument is elaborated, undoing
    a mismatch, which elaborating the arguments then reports as before: so
    the type reaches the choices of the arguments, as a declared
    [list num] reaches each overloaded numeral of a table. *)

val check_boolean : session -> pretype -> unit
(** Require a [when] test to have a type that denotes a truth value, which a proposition does not. *)

val pattern_bindings : session -> prepattern -> (String.t * pretype) list
(** The variables a pattern binds, with their types; a wildcard binds nothing. *)

val elaborate_pattern : session -> state -> pretype -> Math_syntax.term -> prepattern
(** Elaborate a pattern at an expected type. *)

val elaborate_lhs : session -> state -> Math_syntax.term -> preterm
(** Elaborate the left-hand side of a defining equation. *)

val preterm_tyvars : session -> preterm -> string list -> string list
(** The user type variables of a preterm, accumulated. *)

val take_type_defaults : session -> preterm -> unit
(** Give each use of a constant with declared defaults the default of
    every such type variable that elaboration has left undetermined. This
    happens once the whole fragment has been read and every other
    constraint solved, so a default never overrides what the text
    determines, and it waits for nothing: a default written in variables
    that others' defaults determine shares them, as the widths of a chain
    of concatenations do. *)

val to_term : session -> ?lenient:bool -> ?defaults:bool -> ?abbreviated:bool -> ?state:state -> (int -> string) -> preterm -> term
(** The term denoted by a solved preterm, built with the kernel's checked
    constructors, with every dictionary the source left implicit resolved.

    Resolution waits until here because it needs types rather than
    pretypes, and because a class parameter is often not determined until
    the last clause of a declaration has been read. A reading that is only
    being scored for ambiguity is elaborated [~lenient], where an
    unresolved constraint becomes a placeholder rather than an error: the
    key must still tell two readings apart, and the reading that is finally
    chosen is converted again, strictly. A constraint no instance can meet
    at any type the reading may yet settle, such as an absolute value of a
    set, is an error even then: that reading is ill-typed, and the
    readings that remain decide. A constraint only an instance the
    ancestry declares but no import makes visible could meet becomes a
    placeholder that marks the reading as resting on it
    ({!rests_on_hidden}). With [~abbreviated], the variables that stand for
    a proof's abbreviations remain in place of their values. *)

val rests_on_hidden : term -> bool
(** Whether a term elaborated [~lenient] holds the placeholder of a
    dictionary only a hidden instance could supply
    ({!Dictionary.Hidden_only}). Of the readings of a text, those that do
    give way to any that does not, so an instance the ancestry declares
    but no import makes visible never makes a visible reading ambiguous;
    a reading resting on one that is the only reading left is converted
    strictly, which names the import it needs. *)

val to_pattern : session -> ?lenient:bool -> ?defaults:bool -> ?state:state -> (int -> string) -> prepattern -> Match_spec.pattern
(** Build a checked pattern from a solved prepattern. *)

val abbreviation_types : session -> state -> string list
(** The written type variables of the abbreviations and aliases in use. *)

val state_of : session -> ?scope:Namespace.t -> ?pending:(string * simple_type list * simple_type)          list -> ?abbreviations:(string * term) list -> ?avoid:term list -> ?assumptions:term list -> ?documentation:bool -> ?lexed:lexed -> Source.range -> state
(** A declaration cursor retains ranges into its immutable source. The
    type variables of the variables in [avoid], of the propositions in
    [assumptions] and of the claim being proved ([?thesis] and [?case])
    are fixed: a term abbreviation is not polymorphic in them. *)

val fragment : state -> int -> Source.range
(** The source of the tokens read since index [first]; it is an error if there were none. *)

val spelling : state -> int -> string option
(** The spelling of the token at an index, which brackets and term
    constructs are recognised by. *)

val delimited : state -> int -> (arms:bool -> int -> bool) -> Source.range -> unit
(** [delimited st first stop range]: record that the fragment at [range],
    whose first token is at [first], ends at the first index at which
    [stop] holds outside brackets and term constructs
    ({!Parse_session.state.delimiters}). *)

val take_to : session -> state -> (arms:bool -> int -> bool) -> Source.range
(** Consume the tokens up to the first index at which [stop] holds outside
    brackets and term constructs, as {!Fragment.scan} finds it; [~arms]
    says whether the index lies among the arms of a case expression. A
    bracket left open is reported where it opens, and the fragment taken
    is recorded as {!delimited} by [stop]. [take_until st stops]
    stops at one of [stops], where a bar is no stop among the arms of a
    case expression. *)

val take_until : session -> state -> token list -> Source.range
(** The source up to the first of the given tokens at bracket depth zero. *)
