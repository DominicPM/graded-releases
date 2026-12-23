(** Per-invocation search budgets, cancellation and trace delivery.

    Every search, simplification and tactic built on them charges one
    shared control for the work it does, polls it for cancellation, and
    reports what it is doing through it.  No search reads a process-wide
    mutable setting or writes directly to a frontend. *)

(** {1 Configuration} *)

(** One line of trace: the engine that reports it, such as ["blast"] or
    ["simp"], and what it has to say. *)
type event = { engine : string; message : string }

(** What a request allows its searches. [max_steps] is the number of search
    steps shared by computations using this control and its explicit worker
    views; it does not bound arbitrary work performed during a request.
    In particular, {!Theory_loader} gives each source theory its own planned
    step allowance, defaulting to this configuration unless explicit source
    requests add work, and inherits cancellation and trace rather than steps.
    [cancelled] is
    polled as the work goes on and stops it once it answers [true]; and
    [trace], where given, receives every event the searches report, and
    where absent lets them skip building one. *)
type config = {
  max_steps : int;
  cancelled : unit -> bool;
  trace : (event -> unit) option;
}

(** A million steps, never cancelled, and no trace. *)
val default : config

(** {1 Controls} *)

(** One request's control: its configuration and the steps it has left.
    Its atomic counter is shared only by explicit worker views of that request. *)
type t

(** Raised when the configuration's [cancelled] answers [true].  It is not
    an ordinary failure, and no tactic alternative catches it. *)
exception Cancelled

(** Raised, with the kind of the budget and a description of it
    ({!Control_exception.limit}), when work exhausts a budget: the control's
    own steps ({!Control_exception.Steps}), the process's memory
    ({!Control_exception.Memory}), or a guard an engine keeps against
    nontermination, such as the simplifier's per-conversion visit limit
    ({!Control_exception.Allowance}).  A handler acts on the cause, never on
    the wording of the message.  It is not an ordinary failure, and no
    tactic alternative catches it.  A search that merely gives up at a limit
    of its own, such as the reasoner's node limit, fails ordinarily
    instead. *)
exception Resource_limit of Control_exception.limit

val exceeded : ?cause:Control_exception.cause -> string -> 'a
(** {!Control_exception.exceeded}: raise {!Resource_limit} with the message,
    of cause {!Control_exception.Allowance} unless another is given. *)

(** Allocate a fresh counter. The supplied immutable configuration may be
    shared.  A budget below one step raises [Invalid_argument], and a
    request already cancelled raises {!Cancelled}. *)
val start : config -> t

(** Reuse an explicit request control, or allocate a fresh one from [config].
    Cancellation is checked in either case. Callbacks belong to the caller;
    use {!worker} to replace them before entering another domain. *)
val resolve : ?config:config -> t option -> t

(** The immutable configured step allowance of the active request. This does
    not report its remaining shared budget. *)
val maximum_steps : t -> int

(** Run saved proof reconstruction under the current request's control. Calls
    through an older captured control charge this request and observe its
    cancellation instead. The override is domain-local and restored on every
    exit. Nested reconstruction keeps the outer request's budget. *)
val reconstruct : t -> (unit -> 'a) -> 'a

(** [explain_stop control notes] records, for the request of [control], what
    an engine that a cancellation or deadline stopped had met, such as the
    constants a computation could not unfold; the first explanation is kept.
    [notes] begins with ["; "]. *)
val explain_stop : t -> string -> unit

(** The explanation an engine recorded when the request stopped, if any. *)
val stop_explanation : t -> string option

(** Check cancellation without consuming work. A cancellation callback may
    perform observed work: recursive polling of the same control is suppressed
    until the callback returns; other controls are still polled. *)
val poll : t -> unit

(** [observe control action] runs [action] so that work charging no search
    step still sees [control] cancelled: the kernel, the printer and the
    reader charge the {!Work_budget}, and a scope of it opened here polls
    [control] every few dozen charges, raising {!Cancelled} from within
    that work. A printer that reads every display back, or a kernel
    computation, is otherwise deaf to a deadline. *)
val observe : t -> (unit -> 'a) -> 'a

val with_work_limit : steps:int -> exhausted:(unit -> exn) -> t -> (t -> 'a) -> 'a
(** Bound all {!Work_budget} charges in an invocation, including explicit
    native-work charges, without replacing the supplied control or resetting
    its shared search counter. Opening the work scope consumes one charge.
    Pure {!poll} calls consume neither this allowance nor search steps.
    Cancellation is checked before entry, every 64 work charges, before local
    exhaustion, as each uncharged section within it returns, and before
    successful return. On local exhaustion raise the exception returned by
    [exhausted]; parent work and search limits, callback faults and
    cancellation propagate unchanged. [steps] must be positive. Scope
    ownership and callbacks are released on every exit. *)

val bounded_proposal : ?spent:(int -> unit) -> allowance:int -> charge:int -> t -> (unit -> 'a) -> 'a option
(** [bounded_proposal ?spent ~allowance ~charge control search] runs an untrusted
    solver search whose answer is replayed afterwards and which has an exact
    route to fall back on. It first charges [charge] search steps to [control],
    which must be at least one and should grow with the size of the problem.
    Inside [search] the solver charges {!Work_budget.step} rather than
    {!step}: those charges draw on a deterministic local count of [allowance]
    and never reach the shared search counter, so the fine-grained work of a
    bounded numeric search is not priced as proof search.

    [None] means the local count ran out, and the caller takes the exact
    route. At most [limit / charge] proposals fit a request whose search limit
    is [limit], so the search work in it is at most that number times
    [allowance]. Cancellation is polled every 64 local charges as for
    {!with_work_limit}; search-limit exhaustion, cancellation and faults raised
    in [search] propagate unchanged. When the search returns or its local
    count runs out, [spent] is given the local charges it made, so that a
    caller can draw several proposals from one allowance. *)

val with_batched_poll : poll:(unit -> unit) -> ((unit -> unit) -> 'a) -> 'a
(** Supply a scope-local callback which performs [poll] every 64 calls, the
    same bound as {!observe}. Poll immediately before the action and again
    before returning successfully. Action or polling exceptions propagate
    unchanged; a failed action is never masked by another final poll.
    This batches only external cancellation/deadline/memory observation:
    callers must still charge and check every local/parent work allowance on
    every operation. The callback and its counter must not escape the action. *)

(** Poll cancellation and consume one search step, counted by any
    {!Proof_trace} recorder on this domain, raising
    {!Resource_limit} when none is left. These exceptions are not ordinary
    proof failure and must not select a tactic alternative. *)
val step : t -> unit

val charge : t -> int -> unit
(** [charge control n] consumes [n] search steps together, for an engine that
    counts its steps in batches, such as a native solver under
    [Solver_control.with_charge]. It has the effect of [n] calls of {!step},
    observed at the end of the batch: it polls once, before consuming, when
    any of those calls would have polled, and when fewer than [n] steps remain
    it consumes them all before raising {!Resource_limit}. Cancellation and
    exhaustion are therefore seen at most [n - 1] steps later than by separate
    calls. [charge control 0] does nothing, and a negative [n] is refused with
    [Invalid_argument]. *)

val detached : steps:int -> (unit -> 'a) -> 'a option
(** [detached ~steps action] runs [action] with a count of [steps] search
    steps of its own: a step charged within it to any request started
    before it, or to a worker view of one, is drawn from that count instead
    of the request's, while the request's cancellation, trace and memory
    polling apply as before. A request started within [action] keeps its
    own count. [None] means the count ran out, also where a search that ran
    out added what it had done to the message, keeping its cause
    {!Control_exception.Steps}. It is for work whose result
    outlives the request, such as a law cached for later proofs: a request
    then spends the same steps whether it finds the result made or makes
    it, and so succeeds or fails alike. It is also for an optional attempt
    to improve what a request already has, such as a proof at a lower grade
    than one found, which then neither spends the request's steps nor fails
    for want of them. Cancellation, other limits and faults propagate
    unchanged. [steps] must be positive. *)

val limited : steps:int -> (unit -> 'a) -> 'a option
(** [limited ~steps action] runs [action] as an optional attempt that may
    spend no more than [steps] of the request's search steps.  Its steps are
    charged to the request as any are, and also to an allowance of its own,
    so that the request's budget still bounds the work of every attempt
    together, where {!detached} would let attempts run free of it.  [None]
    means the allowance ran out, also where a search that ran out added what
    it had done to the message; the steps spent stay spent.  Where the
    request's own steps run out first, {!Resource_limit} propagates, as do
    cancellation, other limits and faults.  Scopes nest, each with its own
    allowance.  It is for an attempt that another way of proceeding may
    replace, such as a search tried beside others, whose exhaustion should
    refuse that attempt and not end the request.  [steps] must be positive. *)

(** {1 Tracing} *)

(** Whether the control has a trace to report to, or a {!Proof_trace}
    recorder takes events on this domain, so that an engine can skip
    building a message nobody will read. *)
val tracing : t -> bool

val quiet : t -> unit
(** Stop requesting expensive detailed trace messages once a consumer's buffer
    is full. Explicit {!report} calls, such as loading progress, still arrive.
    Budget accounting and cancellation are unaffected. *)

val used : t -> int
(** Steps charged to this request so far; excludes uninstrumented work such
    as parsing and rendering. Safe to read while worker views are active. *)

(** [report control ~engine message] delivers [message] from [engine] to
    the control's trace, if it has one, and to the domain's
    {!Proof_trace} recorder as an event. *)
val report : t -> engine:string -> string -> unit

val forward_trace : t -> event -> unit
(** Deliver an already recorded event only to the configured trace callback.
    A clearable worker forwarding callback uses this instead of {!report},
    which would record the same event into {!Proof_trace} a second time.
    Reconstruction overrides apply as for {!report}; callback exceptions
    propagate unchanged. *)

val worker : ?every_step:bool -> t -> cancelled:(unit -> bool) -> trace:(event -> unit) option -> t
(** A worker view sharing the atomic step counter and trace-suppression flag,
    but using only the supplied callbacks. Creation never invokes callbacks.
    Reconstruction overrides remain domain-local. Steps poll on a cadence
    unless [every_step] is set, for a [cancelled] callback that must run at
    each step, such as one metering an allowance. *)

val has_trace : t -> bool
(** Whether a trace sink exists, even after detailed tracing is suppressed. *)
