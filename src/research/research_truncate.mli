(** Shrinking a tool result that is too large to send, field by field.

    A result beyond the transport's allowance is better sent with its
    largest strings and arrays cut short, and a note of what was cut, than
    replaced whole by a failure that loses the answer it carries. *)

val fit : encodable:(Graded_wire.Json.t -> bool) -> Graded_wire.Json.t -> Graded_wire.Json.t option
(** [fit ~encodable value] is [value] itself if [encodable value], and
    otherwise the first of its progressively shorter forms that is: strings
    cut to 64 KiB, then 8 KiB, then 1 KiB, and arrays cut to their first 2000,
    then 200, then 20 elements. A cut value ends at the last whole UTF-8
    character within its bound. The shortened object gains a
    [truncated] member listing, for each cut field, its path and how much of
    it was omitted, so that the reader knows to ask for less or for the rest
    separately. [None] if no form is encodable, or [value] is not an object. *)
