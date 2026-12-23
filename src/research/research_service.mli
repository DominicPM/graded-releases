(** One shared authority for private semantic research and source proposals. *)
type t

val max_batch_edits : int
(** The maximum number of files in one checked [graded_commit] batch. The
    request, source, proof-search and wall-time budgets still bound the work
    admitted for those files. *)

val create : ?jobs:int -> ?capacity:int -> ?grace:float -> ?authority:Graded.Theory_loader.authority ->
  ?backend:Graded.Theory_document.backend -> ?theory_images:Graded.Theory_image.t ->
  ?headless:bool -> ?fallback:(unit -> string) ->
  ?before_install:(string -> unit) -> ?after_install:(string -> unit) ->
  ?after_remove:(string -> unit) ->
  build:string -> root:string -> Graded.Theory.t -> t
(** The supplied foundation's nominal identity is retained throughout the
    workspace. Newly submitted scratch source has no extension host. Imports
    load through [authority], which an editor shares so that research reuses
    every theory it has checked, with [jobs] concurrent theory checks, as
    {!Graded.Theory_loader.shared_check} runs them. [graded_status] reports
    [build] and [processId] of the process serving it. [headless] (default
    false) identifies a shared headless authority in status; it does not
    claim that an editor supplies live buffers or start a transport listener.
    [fallback], for a standalone service a bridge created, says why it rather
    than a shared authority serves the session; status reports it, when
    called, as [fallback], and [null] without it.
    When supplied, [theory_images] reports the shared authority's trusted
    theory images as [artefacts]: theories loaded from images and from
    source, hits, misses, refusals, writes, bytes and times
    ({!Graded.Theory_image.json}); otherwise [artefacts] reports
    {!Graded.Theory_image.off_json}. Images never replace source checking for
    edited targets or the authority's nominal identities. When supplying
    [authority], configure it with the same provider; otherwise this
    constructor installs it.

    Each bounded operation runs on a pooled domain of its own under its
    step and wall-time limits and the client's cancellation, all observed
    cooperatively. [capacity] bounds those running at once, at most
    {!Graded.Domain_budget.operations}, and defaults to twice [jobs] within
    that bound. A lone connection may run all of them; while another
    connection is attached, or has operations running or waiting, each runs
    at most half of them.
    The rest wait in a queue, taking
    turns across connections, until admitted or until a call's limit or
    cancellation, and [graded_status] reports their positions; a submitted
    job's limit counts from its admission. An operation
    still running its grace after its limit or cancellation, [grace] seconds
    (default 2) and a hundredth of its limit, at most thirty seconds,
    is abandoned: its caller is answered at once, the handles it created are
    discarded, and whatever it later produces is dropped. A domain cannot
    be stopped from outside, so an abandoned operation still holds one, and
    it holds an operation place, unless nothing else runs, and counts
    against its connection's share of running operations until it
    finally ends: that connection runs fewer operations at once, but always
    at least one, and is never refused because of its own runaways. Only
    while as many abandoned operations as the process tolerates
    ({!Graded.Domain_budget.abandoned}) still run are bounded operations
    refused, as [research.unavailable]. How long each
    tool's operations ran persists in the workspace's
    {!Workspace.state_directory} [scheduler], refining estimates of a wait.

    [before_install uri], for fault-injection tests, is called before each
    destination is renamed into place and before each move source is removed
    (by default it does nothing). [after_install uri] is called after a
    destination is renamed but before its directory is synchronised.
    [after_remove uri] is called after a move
    source is unlinked but before its directory is synchronised. An exception
    either hook raises is the installation's. *)

val tools : ?wrap:(string -> (Graded_wire.Json.t -> Graded_wire.Json.t) -> Graded_wire.Json.t -> Graded_wire.Json.t) ->
  t -> Mcp_server.session
(** One connection's session over this authority: its MCP tools, the
    server's load as the session sees it, and the function that ends the
    session. Every result and failure of a tool carries that load
    ({!Research_load.to_json}) as [load], beside its [usage]. Handles are opaque and belong to the
    session: another session's calls never see them. Tool/schema construction
    completes before either live-session or scheduler ownership is published;
    a failed constructor leaves neither behind. Ending the session
    cancels and joins its jobs and releases its handles, even when detaching
    it from the scheduler fails. A session holds at most 2048 handles, of
    which at most 128 contexts; [handle.limit] refuses another. Contexts
    combining the same checked imports share one theory and one charge
    against the session's retained allowance. [wrap name call], for fault-injection tests, replaces
    each tool's operation, which runs as the operation itself would: after
    argument checks, under its limits and on an attempt's domain when
    bounded. Explicit [graded_manage collect] tries nonblocking cache trimming
    even with no configured memory limit, clears disposable fact renderings,
    reports [cacheTrim] authority status and root/slot counts, then collects. Active contexts and weak canonical identities survive. *)

val empty : t -> bool
(** Whether no session holds a research handle. A transport may retire an
    empty standalone service once its connection also owns no calls. *)

val close : t -> unit
(** Cancel outstanding operations and join background jobs, each within its
    grace period, before shutting down, then release the pooled domains
    ({!Research_scheduler.release_domains}). Abandoned operations are not
    joined. *)

val set_documents : t -> Graded.Document_engine.document list -> unit
(** Replace the live editor overlays. Source reads capture a versioned snapshot
    before checking. This must be called by the editor after each state change. *)

val attach_editor : t -> unit
(** Declare that [set_documents] supplies a live editor's buffers. Applied
    edits always replace files on disk; the editor reloads them. Without an
    attached editor, preparing and applying ask the language server serving
    the root, if any, which destinations have unsaved changes. *)

val unsaved : t -> string list -> string list
(** The URIs among these whose theory has a live buffer differing from its
    file: the language server's answer to {!Research_buffers.unsaved}. *)

val buffers : t -> unit -> Research_buffers.buffer list
(** The live editor's buffers, saved or not: the language server's answer to
    {!Research_buffers.open_buffers}. *)

val idle : t -> bool
(** Whether no operation, an application among them, runs or waits, and no
    job runs. *)

val issued : t -> string -> bool
(** Whether a string has the form of a handle this service issues, to any
    session, held or not. *)

val handle_marker : t -> string
(** Text every handle this service issues contains, and no other service's. *)

val standalone : ?before_handoff:(Mcp_server.session -> unit) -> (unit -> t) -> Research_bridge.service
(** Package a freshly created private authority for {!Research_bridge.serve_agent}.
    The producer must transfer a new, unshared authority. Successful return
    transfers ownership to the router; every later constructor failure ends an
    acquired session and closes the authority before propagating. The producer
    owns its own failed construction. [before_handoff] is a synchronous internal
    fault-injection hook after session construction and before callback/record
    packaging, defaults to [ignore], and is never retained or a protocol option. *)
