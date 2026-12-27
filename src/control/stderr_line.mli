(** Whole lines on standard error, for output that several domains or
    threads may print at once, such as the progress of a parallel check. *)

val print : string -> unit
(** [print text] writes [text] and a newline on standard error in one write
    to the channel and flushes it, so that lines printed at once never
    interleave. A formatted print takes the channel's lock once for each
    piece it writes, and [prerr_endline] once for the text and again for the
    newline, so their pieces can mix with another domain's. A standard error
    that can no longer be written, as a pipe whose reader has gone, takes
    the line and raises nothing, and is replaced as {!lost} does. *)

val lost : unit -> unit
(** Replace standard error, found unwritable, as a pipe whose reader has
    gone, by the null device, so that every later write to it, such as an
    exit handler's flush of a buffered formatter, succeeds and goes nowhere
    rather than failing a run that has nothing left to tell that reader. *)

val with_sink : (string -> unit) -> (unit -> 'a) -> 'a
(** [with_sink capture action] runs [action] with every line {!print} is given,
    from any domain, passed to [capture] instead of written, restoring the
    previous destination on every exit. For tests that assert the diagnostics
    a fault produces, which would otherwise reach the terminal. [capture] may
    be called from several domains at once. *)
