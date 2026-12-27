(** What every research operation works against: the workspace and the
    warm theory authority it loads through, the editor's live buffers, and
    the state of the request running on the calling domain.

    The request state is domain-local. A tool call sets it on the domain
    that runs the call's operation, and every kernel-facing operation
    receives the request's control explicitly; no kernel reads it. *)

type combinations
(** The theories the service has joined from checked imports, which no
    table owns: each is held weakly, with the imports it joined. *)

type t = {
  root : string;  (** The workspace's {!Workspace.root}. *)
  workspace : Workspace.t;
      (** Where theories are read and edits written: with libraries, edits
          only to the theories of the libraries it writes ({!Workspace.writable}). *)
  libraries : Library.t option;
      (** The libraries {!workspace} reads and writes, when it was made by
          {!Library.workspace}: an edit that changes a manifest is checked
          against the libraries it proposes, and once applied makes them
          the workspace's. *)
  base : Graded.Theory.t;  (** The foundation, whose nominal identity the workspace keeps. *)
  backend : Graded.Theory_document.backend option;
  jobs : int;  (** Concurrent theory checks of a load. *)
  build : string;  (** The build of the process serving the workspace. *)
  commit_source_limit : int;  (** The authority's aggregate edit source limit in bytes. *)
  authority : Graded.Theory_loader.authority;
  state_lock : Mutex.t;
      (** Held briefly while an application changes a prepared edit's state
          and while that state is read. Applications themselves are
          serialised by the workspace's commit lock file
          ({!Research_commit.with_application}), not by this mutex. *)
  renderings : Proof_tools.renderings;
  documents : Graded.Document_engine.document list Atomic.t;  (** The live editor's buffers. *)
  dependants : Research_dependants.t;
  editor : bool Atomic.t;  (** Whether a live editor supplies {!documents}. *)
  before_install : string -> unit;  (** Told each file's URI before it is replaced or removed. *)
  after_install : string -> unit;  (** Fault-injection hook called after renaming a destination. *)
  after_remove : string -> unit;  (** Fault-injection hook called after unlinking a move source. *)
  combinations : combinations;
}

val create : jobs:int -> ?authority:Graded.Theory_loader.authority -> ?backend:Graded.Theory_document.backend ->
  ?libraries:Library.t ->
  before_install:(string -> unit) -> ?after_install:(string -> unit) -> ?after_remove:(string -> unit) ->
  build:string -> workspace:Workspace.t -> Graded.Theory.t -> t

(** {1 The request on this domain} *)

val cancellation : (unit -> bool) Domain.DLS.key
(** Whether the operation on this domain should stop. *)

val activity_sink : (Graded.Theory_loader.activity -> unit) Domain.DLS.key
(** Told what the theory loader is doing for the operation on this domain. *)

val running_job : Research_scheduler.job option Domain.DLS.key
(** The submitted job this domain runs work for, if any: its wall time may
    exceed a call's because the job is polled rather than awaited, and its
    operations report what they do to the job's polls. *)

val profile_sink : Graded.Theory_loader.profile_observer option Domain.DLS.key
(** The ordinary closure profile observer, when the submitted job requested one. *)

val with_callbacks : ?job:Research_scheduler.job option ->
  ?profile:Graded.Theory_loader.profile_observer option -> cancelled:(unit -> bool) ->
  activity:(Graded.Theory_loader.activity -> unit) -> (unit -> 'a) -> 'a
(** Scope cancellation, activity, and optionally the running job and its profile on this domain,
    where every load started is awaited ({!Graded.Theory_scheduler.demand}).
    All previous values and cleanup callbacks exist before installation;
    every exit restores the enclosing state before backtrace allocation. *)

val active_control : unit -> Graded.Search_control.t option
(** The control of the request running on this domain, if any. *)

val request_theory_steps : unit -> int ref option
(** The theory steps the request running on this domain has observed. *)

val with_request : Research_budget.t -> (Graded.Search_control.t -> 'a) -> 'a * Graded.Search_control.event list
(** Run an operation as this domain's request under the budget: a search
    control with its steps, its wall time from now and the domain's
    {!cancellation}, and a trace of at most 128 events of at most 2048 bytes
    each when the budget asks for one. Within a request already running, the
    operation joins it instead. Root scopes begin with no stale local proof
    reports and clear request/report roots before exception reporting.
    Returns the result and the events recorded. *)

type failed_trace = {
  cause : exn;
  backtrace : Printexc.raw_backtrace;
  trace : Graded_wire.Json.t;
  profile : Graded_wire.Json.t;
}
exception Traced_failure of failed_trace
(** A failed traced action, transported to the tool boundary with its original
    exception/backtrace and a bounded, plain JSON snapshot. The snapshot never
    evaluates or retains term/rule/location renderers, sources or proof states. *)

val traced : ?on_profile:(Graded_wire.Json.t -> unit) -> (Graded.Search_control.t -> 'a) ->
  'a * Graded.Search_control.event list
(** Run a step of the request running on this domain under its control,
    returning the events the request has recorded so far. When the request
    asks for a trace, the step's automation is also recorded as a structured
    trace and profile, given to [on_profile] on success. Failure raises
    {!Traced_failure}; an allocation failure while freezing preserves the
    original exception instead. Raises [Invalid_argument]
    outside a request. *)

val unwrap : ('a, Graded.Diagnostic.t) result -> 'a
(** The value, or raise the diagnostic as {!Graded.Diagnostic.Rejected}. *)

(** {1 Reading and loading} *)

type reading = (Graded.Theory_name.t -> (Graded.Source.t, string) result) * (unit -> (Graded.Theory_name.t * Graded.Source.t) list)
(** A read that reads each source once, and the sources it has read so far.
    Theory loads call the read on several domains at once
    ({!Graded.Theory_loader.load}'s [concurrent_reads]). *)

val capturing : (Graded.Theory_name.t -> (Graded.Source.t, string) result) -> reading
(** Capture what [read] gives. The reading may be called on several domains
    at once, so [read] must allow that too; where two of them read one
    source together, both take the first reading. *)

val captured_read : t -> reading
(** The workspace as the editor shows it: an open buffer in place of its file.
    Without a live editor in this process, the buffers are those every
    language server for the root reports ({!Research_buffers.open_buffers})
    when the reading begins; the files of one that does not answer are read
    from disk. *)

val editor_version : t -> Graded.Source.t -> int
(** The version the editor gives [source]: that of its open buffer, which may
    be checked as the equal disk source, otherwise [source]'s own. *)

val theory_of_uri : t -> string -> Graded.Theory_name.t
(** The theory beneath the root that a tool argument's file URI names
    ({!Workspace.name_of_uri}), refusing any other URI with
    {!Tool_failure.invalid_argument}, its reason naming the rule it breaks. *)

val index_roots : t -> (string * (Graded.Theory_name.t -> bool)) list
(** {!Research_dependants.workspace_roots} of the workspace. *)

val disk_read : t -> reading
(** The workspace as it is on disk, which is what a commit changes. *)

val warn : Graded.Diagnostic.t -> unit
(** Tell the request on this domain of a warning its check raised before the
    check completed, such as a name read as a variable where a constant was
    meant ([term.hidden_constant]), so that the call reports it even if it
    is stopped, by its limit or by cancellation, while a proof searches. It
    reaches the progress display and a stopped call's error, as a warning of
    a theory being loaded does ({!Graded.Theory_loader.Warned}). *)

val workspace : t -> Graded.Theory.workspace
(** What the workspace's checked theories declare ({!Graded.Theory_loader.workspace}),
    for a context the research service imports into itself. *)

val load_through : t -> reading -> Graded.Theory_name.t list -> Graded.Theory.t list * (Graded.Theory_name.t * Graded.Source.t) list
(** Load theories over the warm authority, reading sources through the
    reading; the foundation is the base itself. Returns the theories and the
    sources read. *)

val load_imports : t -> Graded.Theory_name.t list -> Graded.Theory.t list * (Graded.Theory_name.t * Graded.Source.t) list
(** {!load_through} the {!captured_read}. *)

val with_prelude : reading -> Graded.Theory.t -> Graded.Theory_name.t list -> Graded.Theory_name.t list
(** The theories to load so that [theory], extended by importing [names],
    is checked over the prelude, exactly as a source theory outside the
    prelude imports it without naming it
    ({!Graded.Namespace.needs_prelude}): [names] with
    {!Graded.Namespace.prelude} before them, unless the theory already has
    it, [names] already name it, or the workspace supplies no prelude
    source. A theory exports none of its private imports, the prelude among
    them, so importing one of the library's theories does not bring it. *)

val combine : t -> opened:string list -> (Graded.Theory_name.t * Graded.Theory.t) list -> (unit -> Graded.Theory.t * int) ->
  Graded.Theory.t * Research_handles.share
(** [combine environment ~opened imports join]: the theory [join] makes of
    the checked [imports], each loaded by the name it is paired with, with
    the theories [opened] then opened ({!open_imports}), and an estimate of
    the bytes it retains beyond them, together with the
    {!Research_handles.share} a handle retaining it is charged. While such a
    theory is still live, a context combining the same checks again, in the
    same order and opening the same theories, is given it rather than a
    join of its own, so that their handles share one theory and one charge;
    a check that has since changed is another theory, and so another
    combination. At most 16 of the most recent combinations are remembered,
    each weakly with its imports, so that this keeps none alive. Concurrent
    requests for one combination may each join it; all but the first are
    discarded. *)

val open_imports : Graded.Theory.t -> string list -> Graded.Theory.t
(** Open imported theories, as [open import] opens them in a source file:
    their names and notation are usable unqualified. *)

val requester : string
(** How a research load names itself to a load it waits for. *)

val count_theory_steps : unit -> (int -> unit) option
(** Count the steps a library theory checked from source used towards the
    request's observed theory steps; they never draw on its own steps. *)

val check_of : string -> Graded.Theory_name.t -> string
(** Another load's check of a theory, as a wait for it is described:
    ["the editor's check of Top"]. *)

val processor_for : Graded.Theory_name.t -> string
(** A wait for a processor to check a theory on, as it is described:
    ["a free processor to check Top"]. *)

module For_test : sig
  type installed = Callbacks | Request
  val with_installed : (installed -> unit) -> (unit -> 'a) -> 'a
  (** Scoped internal fault injection immediately after domain-state
      installation, with no protocol parameter or global callback registry. *)
end
