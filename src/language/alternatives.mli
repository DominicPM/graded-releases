(** Alternatives separated by bars, where a bar may also be notation.

    Several commands list alternatives separated by [|]: the cases of
    [obtains] and [consider], the clauses of [fun], the rules of
    [inductive], and the equations of a translated notation. Notation may
    also spell [|], as the absolute value [|x|] does, so a bar between two
    terms is not always a separator. Which bars separate is decided by the
    grammar, not by the tokens: a term ends at a bar only where the term
    before it reads, and the text after it still reads as the command's
    remaining alternatives.

    Where several splits read, the earliest wins: a term ends at the first
    bar at which it is complete and after which the alternatives still read.
    So a bar separates wherever it can, and belongs to notation only where
    separating there would leave something that does not read. A delimiter
    that closes itself leaves the grammar very permissive: the rules
    [R |0| | R n ⇒ R |n + 1| | R 1] also read, syntactically, as [R] and then
    [0 ||R n ⇒ R| n + 1|] and [R 1]. So a caller that can elaborate also
    requires the term being cut to be well typed at the type it must have,
    just as ambiguous notation is resolved by types: [R] alone is no
    proposition. The alternatives after the bar are only required to read.
    Parenthesising a term that contains such notation always reads it as one
    alternative.

    Positions are token indices. A reader is written in continuation-passing
    style over them, offering each index at which what it reads could end,
    in order of preference, to its continuation; it succeeds when some
    continuation does. *)

type reader = int -> (int -> bool) -> bool

val token : (int -> bool) -> reader
(** [token matches] reads the one token at an index that [matches]. *)

val sequence : reader -> reader -> reader

val optional : reader -> reader
(** Present in preference to absent. *)

val repeated : reader -> reader
(** Zero or more, preferring more. *)

val term : ends:(int -> int list) -> complete:(int -> int -> bool) -> reader
(** A term from an index [i] ends at one of [ends i], in order, at which
    [complete i e] says the tokens from [i] up to [e] read as a term. *)

val memo : (int -> int -> bool) -> int -> int -> bool
(** Remember a completeness test: each span is parsed at most once. *)

val alternatives : bar:(int -> bool) -> stop:int -> reader -> int -> bool
(** [alternatives ~bar ~stop piece j]: the tokens from [j] up to [stop] read
    as [piece], then any number of [bar] and [piece]. *)

val extent : ends:(int -> int list) -> complete:(int -> int -> bool) -> bar:(int -> bool) ->
  rest:(int -> bool) -> int -> int option
(** Where a term starting at an index ends: the first of its [ends] at which
    it is [complete] and, if that end is a [bar], after which [rest] reads.
    [complete] is asked only of an end that [rest] admits, since it may be
    costly: with a [rest] that never reads, only the ends that are not bars
    are tried. [None] when no end qualifies, for the caller to report as it
    always has, at the first. *)

val ends : ?cancelled:(unit -> bool) -> spelling:(int -> string option) -> stops:string list -> int -> int list
(** Where a term starting at an index could end, among tokens spelled
    [spelling i] ([None] past the end): each bar outside parentheses, braces
    and term constructs, then the first of [stops] outside them, or the end. After
    [case … of] the arms' bars belong to the term, as {!Keywords.construct_end}
    describes. [cancelled] is checked while finding boundaries. *)

val stop : ?cancelled:(unit -> bool) -> spelling:(int -> string option) -> stops:string list -> int -> int
(** The first index from here, outside parentheses, braces and term constructs, spelled
    one of [stops], or the end. [cancelled] is checked while scanning. *)
