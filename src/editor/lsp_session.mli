(** Editor-neutral LSP state machine, independent of process I/O and scheduling.
    Every message it sends for people is a sentence in the style of
    {!Lsp_json.sentence}, citing locations with {!Lsp_json.cite}; published
    diagnostics are presented by {!Lsp_json.diagnostic}. *)
type t
(** The protocol lifecycle, the open documents and their checked views. *)

type job
(** One captured check of one document version, safe to run on another
    domain. *)

type outcome
(** A finished {!job}'s result, to be published by {!finish}. *)

type imports = Checking_notification.imports = { checked : int; total : int; current : Graded.Theory_name.t list }
(** As {!Checking_notification.imports}. *)

type discovery = Checking_notification.discovery = { read : int; found : int; latest : Graded.Theory_name.t }
(** As {!Checking_notification.discovery}. *)

type loading = Checking_notification.loading = Discovering of discovery | Importing of imports
(** How far a running check has loaded its document's imports, as
    {!Checking_notification.loading}. *)

val create : ?authority:Graded.Theory_loader.authority -> ?read:(Graded.Theory_name.t -> (Graded.Source.t, string) result) ->
  ?dependants:(poll:(unit -> unit) -> Graded.Theory_name.t -> Graded.Theory_name.t list) ->
  ?search_work:int -> name_of_uri:(string -> Graded.Theory_name.t) -> Graded.Theory.t -> t
(** [authority] is the warm cache checks share, whose outcomes
    [graded/theories] reports; [read] reads a theory's file, so that a closed
    document's outcome keeps describing its file when the two agree.
    [dependants] names the workspace's theories that import a theory,
    directly or not, or whose documentation links to it, calling [poll]
    between files; a rename reads those that are closed, and without it
    considers only open documents.
    [search_work] is the work limit of [graded/search] (default
    {!Proof_tools.default_work}). [name_of_uri] names a document's theory,
    raising [Invalid_argument] with an explanation for a document that has
    none. *)

(** Every function returning messages ends them with a [graded/theories]
    notification when the state of any theory changed: each open document's
    status, the failure an open document reports in an import, and every
    other theory's outcome in the [authority]. An outcome that no longer
    describes its theory, because its file changed on disk or an import's
    outcome changed ({!Graded.Theory_loader.observation.changed}) or is itself
    outdated, is [outdated], with its verdict and the import that changed;
    a theory the server no longer knows at all is [unchecked]. A file
    change outdates a closed theory's outcome only when the file's text is
    no longer the text the outcome was reached from. Only {!receive} leaves
    outcomes the [authority] has published since the last report to the
    next {!survey}, which the transport takes at its own pace. A theory
    counts as reported only once a notification within the editor
    protocol's limits ({!Graded_wire.Limits.editor}) carries it: a report
    too large to send is split, and a theory too large to describe alone is
    left unreported and said in a log.

    A document's published diagnostics stand until a result of its own
    replaces them, through edits and invalidations alike, or it is closed.
    An open document whose buffer has its file's text, as the [read] of
    {!create} finds it when the document is opened or the file changes,
    checks the file's own source
    ({!Graded.Document_engine.document.source}), which other loads over the
    [authority] read too, so that they share its check; its messages still
    name the buffer's version. *)

val receive : ?cancelled:(Graded_wire.Json.t -> bool) -> t -> Graded_wire.Json.t -> t * Graded_wire.Json.t list
(** Handle a message atomically. Invalid requests receive protocol errors;
    invalid notifications produce logs. Every well-formed edit is applied.
    An open document the server cannot check (it has no theory name, is
    larger than the document limit, or an edit to it could not be applied)
    is kept with an error diagnostic saying why and a [failed] status, and
    answers proof queries with that explanation; any change that removes the
    reason checks it again, and a document whose edits could not be applied
    resumes from its next full-text change or reopening. A file-change
    notification invalidates only theories that are not open, since an open
    document's buffer is what is checked, besides an open document whose
    buffer now has its file's text, which checks the file's source from then
    on. Requests that read a proof's observations replay them, if needed,
    under at most a theory's default allowance of search steps
    ({!Graded.Search_control.default}), and answer [-32800] once the client
    cancels them. Pausing a document whose check has
    not finished publishes a [paused] status. An unexpected exception, such
    as {!Graded.Internal_error.Violated}, answers its request with [-32603]
    and {!Graded.Internal_error.describe}'s text, and an exhausted resource
    ({!Graded.Control_exception.exhaustion}), such as the stack or memory,
    answers it with [-32803] saying which limit was reached; a notification
    logs either. Both leave the session state unchanged. [Cancelled] and
    [Sys.Break] propagate. [cancelled id] reports
    whether the client has since sent [$/cancelRequest] for request [id].
    Long requests ([graded/search]) poll it and then answer [-32800]; a
    transport that cannot see pending input may omit it. *)

val deferred : t -> Graded_wire.Json.t ->
  (t * (cancelled:(unit -> bool) -> Graded_wire.Json.t list)) option
(** For a request that replays proofs or reads many documents (hover,
    definition, references, highlights, renames, completion, code actions,
    syntax, search and the proof state), the session as receiving
    it leaves it, with the document asked the proof state of in view, and
    the computation of the messages {!receive} would send in answer, over
    the session as it was. The computation shares no mutable state with
    the session but caches of its own documents' views, so it may run on
    another domain while the session goes on receiving edits, provided
    such computations run one at a time; [cancelled] says whether the
    client has cancelled the request. [None] for every other message. Which
    requests these are is {!Lsp_request.replays}. *)

val cancelled : Graded_wire.Json.t -> Graded_wire.Json.t
(** [cancelled id] is the reply to the request [id] that the client
    cancelled before it was answered, which is then not computed at all. *)

val dropped : t -> string -> t * Graded_wire.Json.t list
(** [dropped state reason]: a message from the client could not be read, as
    one beyond the size limit or not valid JSON, for [reason]. It may have
    been an edit, so no open document's text can be trusted: each is kept
    out of sync, with a [document.sync] diagnostic saying why, until its next
    full-text change or reopening, as an edit that could not be applied
    leaves it. *)

val next : t -> t * job option * Graded_wire.Json.t list
(** Capture one pending check. The transport chooses its worker scheduling.
    The server checks one document at a time: once a check starts, every
    other pending document's status is sent again, naming the document it
    waits behind. Never raises, except [Cancelled] or [Sys.Break]: any
    other exception is logged and no check starts. *)

val current : t -> job -> bool
(** Whether a running check still addresses the current document version. *)

val preempted : t -> job -> bool
(** Whether a running check should give way to the document in view: its
    own document is out of view, while the one in view, the latest a proof
    state was asked of, waits to be checked. Cancelled, the check leaves its
    document pending, to be checked again after the one in view; what it
    published to the shared cache meanwhile stays. *)

val attend : t -> job -> unit
(** Await a running check from now on if its document is the one in view,
    the latest a proof state was asked of: the check of a document out of
    view is speculative ({!Graded.Theory_scheduler.demand}) until then, so
    that what research requests await goes first. *)

(** Whether a running check that is no longer {!current} still does work its
    successor needs. *)
type relevance =
  | Relevant  (** The check is {!current}. *)
  | Imports_relevant
      (** Only the document's own text has changed since the check began,
          and it still imports every theory the check is loading, while the
          other open documents and the files it reads are as they were: the
          imports the check loads, which it publishes into the [authority],
          are what its successor will load. Only the document's own commands
          are superseded. *)
  | Irrelevant  (** Nothing the check does is still wanted. *)

val relevance : t -> job -> relevance
(** How far a running check is still wanted. Deciding [Imports_relevant]
    reads the import header of the document's current text. *)

val run : ?jobs:int -> ?control:Graded.Search_control.t -> ?backend:Graded.Theory_document.backend ->
  ?on_progress:(Graded.Theory_document.progress -> unit) -> ?on_imports:(loading -> unit) -> ?on_imported:(unit -> unit) ->
  job -> read:(Graded.Theory_name.t -> (Graded.Source.t, string) result) -> outcome
(** Never raises, except [Cancelled] or [Sys.Break]. An
    unexpected exception during the check, or an exhausted resource
    ({!Graded.Control_exception.exhaustion}) such as the stack or memory, becomes an
    outcome that {!finish} reports as that document's failure.
    [on_progress] is called on the checking domain as the document's commands
    are checked; pass each report to {!progress}. [on_imports] is called
    as discovery reads the document's imports, once they are known, and
    again as each one checks or is taken from the cache, possibly from
    another domain but one call at a time, in the order of the changes, so
    that the latest tally is the current one; pass each tally to
    {!importing}. [on_imported] is called, possibly from another domain
    and more than once, once every import has loaded and the document's own
    commands are about to be checked: a check that is only
    [Imports_relevant] may then be cancelled without losing work, since
    what it loaded is published before its cancellation ends it. *)

val progress : t -> job -> Graded.Theory_document.progress -> Graded_wire.Json.t list
(** A [graded/progress] notification for a running check's report, or nothing
    once the check no longer addresses the current document version. *)

val importing : t -> job -> loading -> t * Graded_wire.Json.t list
(** Record a running check's tally of its imports and send its document's
    [graded/status] with it: [checking] while the check is {!current}, and
    [pending] while an edit of the document's text alone has superseded it,
    since it goes on loading the imports until the transport, once edits
    pause, decides its {!relevance}. Every later status of the document
    repeats the tally until the check's outcome is {!finish}ed. Nothing is
    sent once the check no longer loads the document's imports. *)

val failed_check : job -> exn -> outcome
(** The outcome of a check that never produced one: its domain could not be
    started, or {!run} raised. {!finish} reports it as {!run}'s own
    outcome of an unexpected exception or an exhausted resource. *)

val finish : t -> outcome -> t * Graded_wire.Json.t list
(** Publish only version-current outcomes, with a final [graded/progress]
    for a checked document or one that failed in its own text. Stale
    outcomes emit no messages.
    A current check stopped by an unexpected exception, in checking or in
    publishing its result, publishes a failed status and an
    {!Graded.Internal_error.code} diagnostic for its document alone; one
    stopped by an exhausted resource publishes an exhaustion diagnostic under
    that resource's code instead. Never raises, except [Cancelled] or
    [Sys.Break]. *)

type survey
(** The theories whose outcomes the [authority] retains, read from a snapshot
    of a session. *)

val survey : t -> survey
(** Read what the [authority] retains, such as imports a running check, or
    another user of the [authority], has published, as of the given session.
    This is the costly part of a [graded/theories] report, linear in the
    retained theories and their imports, so a transport bounds how often it
    calls this, and calls it off its request loop: it reads only the
    immutable session and the [authority]'s published state, and may run on
    any domain while the transport goes on with later sessions. *)

val adopt : t -> survey -> t * Graded_wire.Json.t list
(** A [graded/theories] notification for theories whose state changed since
    the last one, by the survey. A survey taken before the stale theories or
    the open documents changed, or one no newer than what the session
    already reports, changes nothing. *)

val stopping : t -> bool
(** Whether the client has requested [shutdown] (or [exit]): the transport
    stops scheduling checks, and an end of input is then orderly. *)

val exit_code : t -> int option
(** The process exit status once the client has sent [exit]: 0 after
    [shutdown], otherwise 1. *)

type background
(** One check of closed theories a client asked for with [graded/check],
    with the open documents' text, safe to run on another domain. *)

type background_outcome
(** A finished {!background} check, to be published by {!finish_background}. *)

val next_background : t -> t * background option * Graded_wire.Json.t list
(** Capture the closed theories asked for first, up to 16 of them, once no
    open document waits to be checked, since open documents come first; one
    opened since it was asked for is checked as its document instead. [graded/check] queues a
    theory only when the session has a shared cache. A queued theory is
    reported [pending] in [graded/theories], and a captured one [checking],
    until {!finish_background}. [graded/checks] says how many of the theories
    asked for since none was waiting have been checked. [graded/checkCancel]
    withdraws every queued theory and those being checked, which are then
    reported as they were before they were asked for. *)

val background_current : t -> bool
(** Whether a running background check may continue: the client has not
    requested [shutdown] or withdrawn it. An open document's check may run
    beside it, and shares with it every theory both load. *)

val run_background : ?jobs:int -> ?control:Graded.Search_control.t -> ?backend:Graded.Theory_document.backend ->
  background -> read:(Graded.Theory_name.t -> (Graded.Source.t, string) result) -> background_outcome
(** Check the theories and their imports in one check over the shared cache
    ({!Graded.Theory_loader.shared_check}), which publishes each outcome as
    it completes, reading the open documents' text before [read]. A failure
    blocks only the theories importing it. Cancellation, a failed discovery
    of the imports, an unexpected exception and an exhausted resource,
    memory among them, are outcomes; [Sys.Break] propagates. *)

val failed_background : background -> exn -> background_outcome
(** The outcome of a background check that never produced one, as
    {!failed_check} for a document: cancelled for [Cancelled], and otherwise
    stopped by the exception. *)

val finish_background : t -> background_outcome -> t * Graded_wire.Json.t list
(** End a background check. A theory left without an outcome of its own in
    the cache, as when an import failed, is explained in a log message; its
    own failure is its reported state. When the imports of several theories
    could not be discovered, as for a missing or cyclic import, each is
    queued again first, to be checked by itself, unless the client has
    requested [shutdown]; a theory checked by itself is then explained. *)

val documents : t -> Graded.Document_engine.document list
(** Immutable editor overlays and their checked statuses for the shared research authority. *)
