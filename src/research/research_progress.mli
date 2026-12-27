(** What one research operation is doing while it loads theories, for
    status, a job's poll and a client's heartbeat.

    A load checks several theories at once, and each moves through its own
    states: queued for a processor, checking, or awaiting another load's
    check of it. The tracker therefore keeps a state for every theory under
    way, never only the latest event, which the event of whichever theory
    spoke last would otherwise replace. Events may arrive from any domain. *)

type t

val create : unit -> t

val locate : Graded.Source.range -> int * string
(** The zero-based line and a shortened first line of a command. *)

val record : t -> Graded.Theory_loader.activity -> unit
(** Take a loader's activity into account. A theory's state ends with
    {!Graded.Theory_loader.Finished}; {!Graded.Theory_loader.Checked} and
    {!Graded.Theory_loader.Check_failed}, which follow, only count it. A
    caller's {!Graded.Theory_loader.Surveying} puts a theory whose check
    failed under way again until its own [Finished]. *)

val json : t -> Graded_wire.Json.t
(** [null] before anything has been recorded, and otherwise an object
    [{activity, theories, discovery?, closureTheories?, checkedTheories?,
    failedTheories?, lock?}]. [activity] is ["waiting"] while the theory
    lock is awaited, otherwise ["discovering"] until discovery has found
    every theory the load imports, as {!Graded.Theory_loader.Discovering}
    reports, then ["checking"] while some theory is on a processor,
    ["surveying"] while none is and a failed theory is checked past its
    failures, ["waiting"] while theories are only queued or awaited, and
    ["checked"] when none is under way. [theories] lists the theories under
    way, each as [{theory, state, seconds, quietSeconds}] where [state] is
    ["queued"] (with [for], what it waits for), ["checking"] (with
    [commands], the commands checked, [line], counted from zero, and
    [command], the first line of the command now being checked, and
    [warnings], what its check has warned about so far, at most five, those
    saying a name was misread first ({!Research_diagnostic.misreadings_first})),
    ["surveying"] (with [commands], the commands surveyed after its first
    failure, and [line], [command] and [warnings] as for checking, the
    warnings kept from before the failure) or
    ["awaiting"] (with [for] and [holder], the request whose check is
    awaited); [seconds] is how long the theory has been in that state and
    [quietSeconds] how long since it last reported anything: while a theory
    checks, how long its current command has run. [discovery], while
    discovering, is [{read, found, latest}]: [read] of the [found] theories
    named so far are read, and [latest] was read last. [closureTheories]
    counts the theories of the closures of the operation's loads, each load
    counted apart, [checkedTheories] those checked or reused so far, and
    [failedTheories] names, in the order they failed, those whose own check
    failed; a theory importing a failed one is in neither list. [lock]
    describes a wait for the theory lock as [{for, holder}]. *)

val text : t -> string option
(** The same in a sentence for a progress notification, with the first
    warning of a theory under way, a misread name before anything else, or
    [None] before anything has been recorded. *)
