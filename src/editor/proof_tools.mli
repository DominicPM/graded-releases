(** Bounded, read-only searches against immutable proof observations.
    These operations never publish a theorem or modify a document. *)
type renderings
(** A concurrent cache for four ephemeron-keyed lexical theories. Fact,
    theorem and source graphs are retained only while the exact theory is
    independently live. Each holds at most 8 MiB of rendered statements.
    Cache locks cover lookup and installation only; independent searches and rendering run concurrently. *)

val renderings : unit -> renderings

val clear : renderings -> int
(** Drop all cached theory slots and return the number removed (at most four,
    including expired weak slots). In-flight searches keep their local table
    and finish normally; later searches reconstruct equivalent renderings.
    This changes no theory, theorem, query result or nominal identity. *)

exception Cancelled

val default_work : int
(** The work limit of a search unless its caller gives one. *)

val search : ?control:Graded.Search_control.t -> ?cancelled:(unit -> bool) -> ?work:int -> renderings -> Queries.t ->
  Queries.cursor -> Graded_wire.Json.t -> Graded_wire.Json.t
(** [control] governs any replay of the selected proof's observations, as
    {!Queries.selected_snapshot} describes. Search visible facts by text or a first-order conclusion pattern, optionally
    filtering by the selected goal's allowance. Results are capped at 100.
    A name-only query renders only the statements it returns. Conclusion
    matching also finds facts whose polymorphic conclusion can instantiate to
    the query, retaining the rigidity of their hypotheses and context.
    Every visible fact is tested by grade, pattern and name. Statements are
    then searched in fact order while their summed conclusion sizes stay
    within [work] (default {!default_work}), charged alike whether or not a
    statement was already rendered, so the reply is a function of the
    request and the context alone. A search that stops early replies
    [complete: false], its [total] a lower bound, with an explanatory
    [message]. [cancelled] is polled between facts; when it returns true the
    search raises {!Cancelled} rather than answering. A request is refused
    as {!search_context} refuses it. *)

type grades =
  | Labels  (** Each grade as its printed label alone. *)
  | Details  (** Each grade's label and world. *)

type query = {
  text : string;  (** Case-insensitive name words; all must occur. *)
  pattern : Graded.Source.t option;
  (** A first-order conclusion pattern, in the source its caller locates it in, or [None] for none. *)
  compatible_only : bool;  (** Only facts whose grade is within the selected goal's bound. *)
  names_only : bool;  (** Match the words against names only, rendering no other statement. *)
  offset : int;  (** The zero-based index of the first match returned. *)
  limit : int;  (** The most matches returned, from 1 to 100. *)
  grades : grades;
  locate : Graded.Source.range -> Graded_wire.Json.t option;
  (** How a fact's origin is reported, or [None] for an origin the caller cannot locate for its reader. *)
}

val default_query : query
(** No words or pattern, every fact, the first 100 matches, grades in
    detail and origins as LSP locations. *)

val query_of_json : Graded_wire.Json.t -> query
(** The editor's request: its [query], [pattern], [compatibleOnly] and
    [namesOnly] members over {!default_query}, an empty pattern being none. *)

val search_context : ?cancelled:(unit -> bool) -> ?work:int -> renderings -> Queries.display ->
  theory:Graded.Theory.t -> abbreviations:(string * Graded.Kernel.term) list ->
  fixed:Graded.Kernel.term list -> goal:Graded.Tactics.goal option ->
  local:(string * Graded.Kernel.thm list) list ->
  query -> Graded_wire.Json.t
(** Editor-neutral candidate retrieval over the same dictionary-aware matcher,
    as {!search} describes, returning the page of at most [limit] matches
    from [offset], with [nextOffset] when more follow. [names_only] avoids
    rendering unrelated facts; [compatible_only] compares the actual theorem
    grade with the selected goal's bound. Statements and hypotheses are
    presented as the display gives them. Retrieval is advisory.

    The pattern is a proposition read in the theory's scope with the
    abbreviations, every free name in it but those of [fixed] matching any
    term. A text or pattern longer than 4096 bytes is refused with
    {!Graded_wire.Json.Schema} at the request's member, [query] or
    [pattern], and a pattern that cannot be read with
    {!Graded.Diagnostic.Rejected}, located in the pattern's source and
    explaining how to write one. Raises [Invalid_argument], as a broken
    precondition, for a negative offset or a limit outside 1 to 100. *)
