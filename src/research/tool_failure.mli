(** The one shape of every failed tool call: a stable [code], the [error]
    it describes, a structured [diagnostic] when the failure is located in
    source, and whether the same call may succeed if retried later
    ([retryable]), and after how long ([retryAfterSeconds]) where the server
    can say. A failed call's result is this value as JSON,
    [{code, outcome, error, diagnostic?, errors?, retryable?, retryAfterSeconds?}],
    where [errors] lists every failure of one that has several, beside the
    call's [usage] when the research service measured it and the server's
    [load] when it reported it. A requested failed proof trace can also carry
    bounded plain [trace] and [profile] observations without lazy proof renderers.

    The codes are stable; a client branches on them, never on the text:
    - [argument.invalid]: an argument is missing, unknown, of the wrong type
      or out of range, or arguments conflict; the text names the argument;
    - [handle.unknown], [handle.kind], [handle.in_use], [handle.limit]: a
      handle that this connection does not hold, one of another kind than
      the argument takes, one still needed by another, and a session that
      holds as many handles as it may;
    - [handle.lost]: a handle that a shared research authority issued to
      this session before a bridge lost it, as when the editor restarted its
      language server, which is gone whatever serves the session now; the
      text names the lost handles the call gave;
    - [branch.proved], [branch.open], [branch.foreign]: a proof operation on
      a branch already proved, one that needs a finished proof, and a helper
      whose declarations the destination cannot see;
    - [source.unavailable], [source.version]: a source that cannot be read,
      and a live document no longer at the version asked for;
    - [context.stale]: a context whose sources changed since it was opened;
    - [commit.destination_changed], [commit.dependency_changed],
      [commit.key_conflict], [commit.unsaved], [commit.editor],
      [commit.embedded_ml], [commit.replacement], [commit.breaks],
      [commit.errors], [commit.documentation], [commit.importers], [commit.links], [commit.structure], [commit.style],
      [commit.text_file], [commit.text_file_changed], [commit.batch], [commit.applied],
      [commit.refused]: an
      edit's destination or a dependency changed since its base, an
      idempotency key or token already used otherwise, unsaved editor
      changes in the destination, a live editor that this connection is not
      attached to, new embedded OCaml, a replacement that does not apply, an
      edit that breaks a later command or an importing theory, edited files
      whose every failure was asked for, with those failures as [errors],
      edited files whose documentation warns, with the warnings as [errors], a
      deletion whose direct importers the batch leaves as they are, an edit
      that leaves a library directory's owner incomplete or breaks the
      library's placement and naming conventions where it acts, one that gives a
      library file a style finding it did not have, a
      [textFile] the server may not read, one whose content changed since
      preparing, a batch member addressed on its own, a token refreshed
      once it was applied, in whole or in part, and a batch a member of
      which was refused on applying, with every member's receipt as
      [errors] (retryable with the same idempotency key);
    - [commit.source_changed], [commit.source_limit],
      [commit.record_too_large], [commit.import_index]: a move source or
      deleted file changed since preparing, a proposal beyond the source
      limits, an application whose receipt would exceed its record's limit,
      and the theories beneath the root that could not be indexed for their
      imports (retryable when a file changed or vanished while it was read);
    - [commit.read_only]: an edit, move source or deletion of a theory
      that the session's library does not own, as one of a library it
      requires, whose files the session reads but does not change;
    - [commit.build_mismatch]: a preparation or application asked of an
      authority of another build than the bridge attached to it, whose
      style, structure and proof rules would decide it, by a bridge that did
      not allow that ([--allow-build-mismatch]);
    - [commit.indeterminate]: an application replayed from the intent of one
      that was interrupted before its end was recorded, as when the server
      ended during it, in which a file holds neither its text before the
      application nor the text it intended, with the files and their
      outcomes as [errors]; applying again cannot settle it, so the caller
      prepares the edit again against their current content;
    - [checkpoint.source_changed], [checkpoint.format],
      [checkpoint.unresumable]: a checkpoint's source changed since it was
      saved, a recipe of another format, and a resumed checkpoint whose
      command boundary is gone;
    - [job.running], [job.limit]: a job released while it runs, and one
      submitted while as many run as may;
    - [capacity], [research.unavailable]: the server cannot take the call
      now (retryable);
    - [capacity.saturated]: so many operations run or are queued that this
      one's wait for a place and its tool's typical run would exceed its
      limit; retry after
      [retryAfterSeconds], or submit it as a job, which waits its turn;
    - [research.authority_lost]: a call that a bridge relayed to a shared
      authority which went away before answering it, or that a server
      stopping cancelled, so that whether it ran, and what it changed, is
      unknown, and the handles that authority issued are gone;
    - [research.timeout], [research.cancelled]: an operation that reached
      its time limit (retryable with a longer one) or was cancelled;
    - [workspace.io]: the file system refused an operation;
    - the code of a source diagnostic, such as [parse.input] or
      [proof.failed], with the diagnostic itself;
    - [internal.exception], [request.resource_limit],
      [resource.stack_exhausted], [response.unencodable]: a fault of Graded,
      an exhausted resource, and a result too large or deep to send;
    - [resource.memory_exhausted]: the process could not allocate the
      memory the call needed (retryable once other work has finished);
    - [operation.failed]: a refusal that no other code describes. *)

module Code : sig
  type t =
    | Argument_invalid  (** [argument.invalid] *)
    | Branch_claim_limit  (** [branch.claim_limit] *)
    | Branch_foreign  (** [branch.foreign] *)
    | Branch_open  (** [branch.open] *)
    | Branch_proved  (** [branch.proved] *)
    | Capacity  (** [capacity] *)
    | Capacity_saturated  (** [capacity.saturated] *)
    | Checkpoint_format  (** [checkpoint.format] *)
    | Checkpoint_source_changed  (** [checkpoint.source_changed] *)
    | Checkpoint_unresumable  (** [checkpoint.unresumable] *)
    | Commit_applied  (** [commit.applied] *)
    | Commit_batch  (** [commit.batch] *)
    | Commit_breaks  (** [commit.breaks] *)
    | Commit_build_mismatch  (** [commit.build_mismatch] *)
    | Commit_dependency_changed  (** [commit.dependency_changed] *)
    | Commit_destination_changed  (** [commit.destination_changed] *)
    | Commit_documentation  (** [commit.documentation] *)
    | Commit_editor  (** [commit.editor] *)
    | Commit_embedded_ml  (** [commit.embedded_ml] *)
    | Commit_errors  (** [commit.errors] *)
    | Commit_import_index  (** [commit.import_index] *)
    | Commit_importers  (** [commit.importers] *)
    | Commit_indeterminate  (** [commit.indeterminate] *)
    | Commit_key_conflict  (** [commit.key_conflict] *)
    | Commit_links  (** [commit.links] *)
    | Commit_read_only  (** [commit.read_only] *)
    | Commit_record_too_large  (** [commit.record_too_large] *)
    | Commit_refused  (** [commit.refused] *)
    | Commit_replacement  (** [commit.replacement] *)
    | Commit_source_changed  (** [commit.source_changed] *)
    | Commit_source_encoding  (** [commit.source_encoding] *)
    | Commit_source_limit  (** [commit.source_limit] *)
    | Commit_structure  (** [commit.structure] *)
    | Commit_style  (** [commit.style] *)
    | Commit_text_file  (** [commit.text_file] *)
    | Commit_text_file_changed  (** [commit.text_file_changed] *)
    | Commit_unsaved  (** [commit.unsaved] *)
    | Context_stale  (** [context.stale] *)
    | Handle_in_use  (** [handle.in_use] *)
    | Handle_kind  (** [handle.kind] *)
    | Handle_limit  (** [handle.limit] *)
    | Handle_lost  (** [handle.lost] *)
    | Handle_memory_limit  (** [handle.memory_limit] *)
    | Handle_shared  (** [handle.shared] *)
    | Handle_unknown  (** [handle.unknown] *)
    | Internal_exception  (** [internal.exception] *)
    | Job_limit  (** [job.limit] *)
    | Job_no_profile  (** [job.no_profile] *)
    | Job_running  (** [job.running] *)
    | Operation_failed  (** [operation.failed] *)
    | Request_resource_limit  (** [request.resource_limit] *)
    | Research_aborted  (** [research.aborted] *)
    | Research_authority_lost  (** [research.authority_lost] *)
    | Research_cancelled  (** [research.cancelled] *)
    | Research_timeout  (** [research.timeout] *)
    | Research_unavailable  (** [research.unavailable] *)
    | Resource_memory_exhausted  (** [resource.memory_exhausted] *)
    | Resource_memory_pressure  (** [resource.memory_pressure] *)
    | Resource_stack_exhausted  (** [resource.stack_exhausted] *)
    | Response_unencodable  (** [response.unencodable] *)
    | Source_context_unavailable  (** [source.context_unavailable] *)
    | Source_unavailable  (** [source.unavailable] *)
    | Source_version  (** [source.version] *)
    | Workspace_io  (** [workspace.io] *)
    | Diagnostic of string
        (** The code of a source diagnostic, such as [parse.input], that a failure carries, or one a lower
            layer reports that no constructor names. *)
  (** What failed, by the stable code a client branches on. Each constructor is
      the code its comment spells; {!to_string} is that wire text, and {!of_string}
      reads it back, any other text being a {!Diagnostic}. The codes are described below. *)

  val to_string : t -> string
  (** The code as it appears in a failed call's result. *)

  val all : t list
  (** Every code but {!Diagnostic}, whose spellings {!of_string} reads. *)

  val of_string : string -> t
  (** The code a wire text names, the inverse of {!to_string} on {!all}, and
      otherwise a {!Diagnostic}; total. *)
end

(** What a failure says of the work it stopped, one word whatever its code,
    so that a client tells a verdict from a computation that did not finish
    without knowing every code. Every result a call returns is final: no
    research call returns while proof work it started still runs, so no
    outcome is pending. *)
module Outcome : sig
  type t =
    | Failed
        (** [failed]: checking ran to its end and decided that the input
            fails, as a method that does not prove its goal, a source error
            or an edit that breaks an importer: a verdict on the input. *)
    | Exhausted
        (** [exhausted]: a step, work, size, stack or memory budget ran out
            before checking decided, as a method that spent its [maxSteps]:
            no verdict; another budget or a smaller step may decide. *)
    | Timeout
        (** [timeout]: the call's [seconds] ran out while it ran, as a method
            that does not terminate: no verdict; the error names what was
            running. *)
    | Cancelled
        (** [cancelled]: the call was cancelled, or the server stopped or was
            lost, before the call ended: no verdict. *)
    | Defect  (** [defect]: a fault of Graded, not of the input. *)
    | Refused
        (** [refused]: the call did not run as asked, for its arguments, its
            handles, a guard on the source or the server's capacity; the work
            it names was not attempted. *)

  val to_string : t -> string
  (** The word, as a failed call's result spells it. *)

  val all : t list
end

type t = {
  code : Code.t;
  error : string;
  diagnostic : Graded_wire.Json.t option;
  errors : Graded_wire.Json.t list;
  (** Every failure, where the call reports several; [diagnostic] is then
      the first one's. *)
  retryable : bool;
  retry_after : int option;  (** Seconds after which a retry may succeed, where the server can say. *)
  exhausted : bool;
  (** Whether the failure is a budget that ran out before checking decided,
      as a source diagnostic's {!Graded.Diagnostic.t.exhausted} says. *)
  usage : Graded_wire.Json.t option;  (** What the call used, where the service measured it. *)
  trace : Graded_wire.Json.t option;  (** Bounded plain events, only for a requested failed trace. *)
  profile : Graded_wire.Json.t option;  (** A renderer-free failed profile, only when requested. *)
  load : Graded_wire.Json.t option;  (** The server's load as the call failed, where it reported it. *)
}

val make : ?diagnostic:Graded_wire.Json.t -> ?errors:Graded_wire.Json.t list -> ?retryable:bool -> ?retry_after:int ->
  ?exhausted:bool -> Code.t -> string -> t
(** [make code error], with no usage or load; [errors] defaults to none and [retryable] and
    [exhausted] to [false], except that a failure with [retry_after] is retryable. *)

val outcome : t -> Outcome.t
(** What the failure says of its work: a source diagnostic's code is
    {!Outcome.Exhausted} when [exhausted] and otherwise {!Outcome.Failed};
    [request.resource_limit] and the [resource.*_exhausted] codes are
    exhausted; [research.timeout] a timeout; [research.cancelled],
    [research.aborted], [research.authority_lost] and [commit.indeterminate]
    cancelled; [internal.exception] a defect; the refusals of a checked
    edit ([commit.breaks], [commit.errors], [commit.importers],
    [commit.documentation], [commit.links], [commit.structure],
    [commit.style]) and [operation.failed] failed; and every other code
    refused. *)

exception Failed of t
(** A tool call's failure, raised by the tool and answered at the call's
    boundary as a failed tool result. *)

val fail : ?diagnostic:Graded_wire.Json.t -> ?retryable:bool -> ?retry_after:int -> Code.t -> string -> 'a
(** [fail code error] raises {!Failed} with [make]'s failure. *)

val invalid_argument : string -> 'a
(** Raise {!Failed} with code [argument.invalid]. *)

val of_exception : exn -> t option
(** The failure an exception stands for at a tool call's boundary: {!Failed}
    as it is; {!Graded_wire.Json.Schema} as [argument.invalid], its text
    naming the argument at fault; the typed refusals of the kernel and the input,
    {!Graded.Refusal.Refused}, as [operation.failed]; [Sys_error] and
    [Unix.Unix_error] as [workspace.io]; an exhausted resource under its own
    code, retryable when it is {!Graded.Control_exception.exhaustion}'s
    [transient] and always [exhausted]; and any other exception that a call's boundary confines
    ({!Graded.Control_exception.confined}), [Invalid_argument] among them,
    as [internal.exception]: a tool refuses its arguments with
    {!invalid_argument}, never [Invalid_argument]. [None] for an exception
    the boundary does not confine, which propagates. *)

val to_json : t -> Graded_wire.Json.t
(** The failure as a tool result's value, its [outcome] spelt by
    {!Outcome.to_string}. The [diagnostic],
    [retryAfterSeconds], [usage], [load], [trace] and [profile] members are
    present only when there is one, [errors] only when there are some, and [retryable] only
    when it is [true]. Optional trace/profile data is omitted if it would exceed
    the managed-result transport allowance; the original failure is preserved. *)
