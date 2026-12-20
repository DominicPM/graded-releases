(** The one shape of every failed tool call: a stable [code], the [error]
    it describes, a structured [diagnostic] when the failure is located in
    source, and whether the same call may succeed if retried later
    ([retryable]), and after how long ([retryAfterSeconds]) where the server
    can say. A failed call's result is this value as JSON,
    [{code, error, diagnostic?, errors?, retryable?, retryAfterSeconds?}],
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

type t = {
  code : string;
  error : string;
  diagnostic : Graded_wire.Json.t option;
  errors : Graded_wire.Json.t list;
  (** Every failure, where the call reports several; [diagnostic] is then
      the first one's. *)
  retryable : bool;
  retry_after : int option;  (** Seconds after which a retry may succeed, where the server can say. *)
  usage : Graded_wire.Json.t option;  (** What the call used, where the service measured it. *)
  trace : Graded_wire.Json.t option;  (** Bounded plain events, only for a requested failed trace. *)
  profile : Graded_wire.Json.t option;  (** A renderer-free failed profile, only when requested. *)
  load : Graded_wire.Json.t option;  (** The server's load as the call failed, where it reported it. *)
}

val make : ?diagnostic:Graded_wire.Json.t -> ?errors:Graded_wire.Json.t list -> ?retryable:bool -> ?retry_after:int ->
  string -> string -> t
(** [make code error], with no usage or load; [errors] defaults to none and [retryable] to
    [false], except that a failure with [retry_after] is retryable. *)

exception Failed of t
(** A tool call's failure, raised by the tool and answered at the call's
    boundary as a failed tool result. *)

val fail : ?diagnostic:Graded_wire.Json.t -> ?retryable:bool -> ?retry_after:int -> string -> string -> 'a
(** [fail code error] raises {!Failed} with [make]'s failure. *)

val invalid_argument : string -> 'a
(** Raise {!Failed} with code [argument.invalid]. *)

val of_exception : exn -> t option
(** The failure an exception stands for at a tool call's boundary: {!Failed}
    as it is; {!Graded_wire.Json.Schema} as [argument.invalid], its text
    naming the argument at fault; the kernel's and the input's typed
    refusals, and [Failure], with which the theory and proof layers still
    refuse some input, as [operation.failed]; [Sys_error] and
    [Unix.Unix_error] as [workspace.io]; an exhausted resource under its own
    code, retryable when it is {!Graded.Control_exception.exhaustion}'s
    [transient]; and any other exception that a call's boundary confines
    ({!Graded.Control_exception.confined}), [Invalid_argument] among them,
    as [internal.exception]: a tool refuses its arguments with
    {!invalid_argument}, never [Invalid_argument]. [None] for an exception
    the boundary does not confine, which propagates. *)

val to_json : t -> Graded_wire.Json.t
(** The failure as a tool result's value. The [diagnostic],
    [retryAfterSeconds], [usage], [load], [trace] and [profile] members are
    present only when there is one, [errors] only when there are some, and [retryable] only
    when it is [true]. Optional trace/profile data is omitted if it would exceed
    the managed-result transport allowance; the original failure is preserved. *)
