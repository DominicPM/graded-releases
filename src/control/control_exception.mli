(** Exceptions that carry control rather than report a failure.

    Cancellation, an exhausted budget, and the runtime's [Out_of_memory],
    [Stack_overflow] and [Sys.Break] must reach the code that started the
    work. A handler that contains failures, turning any exception into a
    diagnostic, a placeholder or a skipped item, re-raises these: no tactic
    alternative, search or fallback may catch them. A fault of Graded itself
    is not control: see {!Internal_error}.

    The code that started the work decides what becomes of them:
    - A per-document or per-request boundary, where one document's check or
      one call began (the language server's checks and requests, an MCP tool
      call or submitted job), {e confines} an exhausted resource, as
      {!exhaustion} reports it: one input nested too deeply, too costly, or
      needing more memory than the process can obtain, must not stop a
      server that serves others. The boundary reports the limit under its
      own code and keeps serving. [Cancelled] and [Sys.Break] still
      propagate from there.
    - An entry point's top level, a command-line tool or a kernel service
      request, lets every control exception propagate to its runtime or
      caller.

    The runtime raises [Out_of_memory] only when one allocation in the major
    heap fails, such as a large array or string; the heap is left
    consistent, and what the abandoned work allocated becomes garbage. A
    failed small allocation is a fatal error of the runtime instead, which
    no handler sees. So a boundary can confine [Out_of_memory] like any
    exhausted resource, where propagating it would end a server, and every
    session it serves, for one request that asked too much while memory was
    short. *)

exception Cancelled
(** A request was cancelled; {!Search_control.Cancelled} is this exception. *)

type cause =
  | Steps  (** The search steps of a request were spent. *)
  | Memory  (** The process reached its memory budget. *)
  | Allowance  (** A bound of another kind: the size, depth or node count of an input, or the work an engine allows itself. *)
(** Which budget a {!limit} reports, so that a handler acts on the kind of
    limit and never on the wording of its message. *)

type limit = { cause : cause; message : string }
(** An exhausted budget: its {!cause}, and a lower-case sentence fragment
    saying which limit was reached, for whoever reads the report. *)

exception Resource_limit of limit
(** A budget was exhausted; {!Search_control.Resource_limit} is this
    exception. *)

val limit : ?cause:cause -> string -> exn
(** [limit message] is [Resource_limit] of [message], whose cause is
    {!Allowance} unless [cause] says another. *)

val exceeded : ?cause:cause -> string -> 'a
(** [exceeded message] raises [limit message]. *)

val extend : limit -> string -> limit
(** [extend limit text] is [limit] with [text] appended to its message, for
    a handler that adds what it knows and raises the limit again: the cause
    is kept. *)

val is_control : exn -> bool
(** Whether an exception is one of the above, the kernel's
    {!Work_budget.Exhausted}, which ends a bounded kernel computation, or
    [Out_of_memory], [Stack_overflow] or [Sys.Break], or private pending work-poll
    fault transport. That transport propagates to its actual owning scope
    before ordinary resource/error classification. *)

type exhaustion = {
  code : string;
  message : string;
  transient : bool;  (** Whether the same work may succeed once other work has released what it holds. *)
}
(** An exhausted resource as a boundary reports it: a stable code, a
    lower-case sentence fragment saying which limit was reached, and whether
    retrying may help. *)

val exhaustion : exn -> exhaustion option
(** The exhausted resource a control exception reports, which a
    per-document or per-request boundary confines: [Stack_overflow] under
    [resource.stack_exhausted], [Out_of_memory] under
    [resource.memory_exhausted], the one that is [transient], and
    {!Resource_limit} and {!Work_budget.Exhausted} under
    [request.resource_limit]. [None] for any other exception, [Cancelled]
    and [Sys.Break] among them. *)

val confined : exn -> bool
(** Whether a per-document or per-request boundary confines the exception:
    it is not a control exception, or it is one that {!exhaustion} reports.
    This classification allocates no diagnostic or option, so exception guards
    can use it while recovering from memory exhaustion. *)

val cleanup_first : finally:(unit -> unit) -> (unit -> 'a) -> 'a
(** [cleanup_first ~finally action] runs [finally ()] when [action ()] returns
    or raises. On failure it restores resources before allocating a backtrace,
    so even an exhausted request can release its slot. If [finally] raises,
    its exception takes precedence. *)
