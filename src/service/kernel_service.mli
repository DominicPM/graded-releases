(** Server-owned kernel objects for isolated extension workers. Nothing in this
    API deserialises a theorem. The transport carries structured requests and
    references; each reference is checked against its session, kind
    and nominal signature before use. *)
type t

type kind = Type_kind | Term_kind | Theorem_kind

type error = { code : string; message : string; step : int option }
(** Every operation reports failure as an [error]. A refusal is reported by
    its origin: a kernel rule's condition under [kernel.rejected], a refusal
    of an inapplicable step or for grade under [request.refused], and a
    procedure's fault as an internal error. An exception with no
    specific code, such as {!Internal_error.Violated}, is reported under
    {!Internal_error.code} with {!Internal_error.describe}'s text. A control
    exception ({!Control_exception.is_control}) propagates. A caller's poll
    fault belongs to the enclosing work-budget owner and also propagates;
    its origin is not a fault in the service's operation. The host's own
    {!rebase}, {!transaction} and {!invocation} raise [Invalid_argument] when
    misused, as from a domain other than the one that created the service. *)

exception Interrupted of exn * Printexc.raw_backtrace
(** An exception raised by a poll made {!interruptible}. *)

val interruptible : (unit -> unit) -> unit -> unit
(** Wrap a {!Work_budget} poll so that its exceptions, such as cancellation or
    a deadline, propagate through service operations as {!Interrupted} rather
    than becoming errors, preserving transaction rollback. *)

val create : ?max_objects:int -> Theory.t -> t
(** At most [max_objects] (default 100,000) references are live at once;
    exceeding the limit is a [service.capacity] error stating it. *)

val theory : t -> Theory.t

val rebase : t -> Theory.t -> unit
(** Select the next checked logical context between commands. Retained handles
    remain subject to nominal signature admission on every use; objects from a
    sibling theory cannot be used until its declarations are imported. This
    operation belongs to the host and is unavailable through RPC. Raises
    [Invalid_argument] during a transaction. *)

val transaction : t -> (unit -> 'a) -> 'a
(** Group requests from one extension invocation. An exception restores the
    object table, including references published by successful batches.
    Allocated identities are never reused. Transactions may nest; rebasing
    during a transaction is rejected. *)

val invocation : t -> (unit -> 'a) -> 'a
(** Run one proof invocation as a transaction whose references are withdrawn
    when it completes, successfully or not, so a long document cannot exhaust
    the object table. Identities are never reused, so a withdrawn reference is
    later rejected as unknown. *)

val batch : t -> Kernel_request.operation list ->
  (Kernel_request.reference list list, error) result
(** Publish a whole batch atomically. Failure retains the original object
    table. Later operations may refer to earlier results in this batch. A
    batch never changes the theory: the protocol has no declaration operation. *)

module For_test : sig
  val batch : ?before_commit:(unit -> unit) -> before_operation:(int -> unit) ->
    t -> Kernel_request.operation list ->
    (Kernel_request.reference list list, error) result
  (** Inject a service-internal fault immediately before an operation's
      evaluation, inside the ordinary batch error/rollback boundary. The hook
      must not reenter or mutate the service. It is invocation-local, is never
      retained or installed globally, and cannot be supplied through RPC.
      [before_commit] runs after the response value is boxed but before any
      object-table publication. It follows the same fault classification and
      rollback contract. The normal entry point uses inert hooks. *)

  val scoped : ?after_enter:(unit -> unit) -> ?before_diagnostics:(unit -> unit) ->
    retain:bool -> t -> (unit -> 'a) -> 'a
  (** Exercise transaction/invocation ownership failures. [after_enter] runs
      after the depth claim but before the action; [before_diagnostics] runs
      only on failure, after both object rollback and depth restoration, before
      backtrace collection. Hooks are invocation-local and must only observe
      or raise; they cannot be installed globally or supplied through RPC.
      [retain=true] uses transaction success semantics; [false] uses invocation
      withdrawal. The normal entry points use the identical guarded path. *)
end

val theorem : t -> Kernel_request.reference -> (Kernel.thm, error) result
(** Server-side extraction for proof finalisation; not an RPC payload. *)

val kind : t -> Kernel_request.reference -> (kind, error) result

val render : t -> Kernel_request.reference -> (string, error) result

(** Read-only descriptions of certified objects. Symbol identities distinguish
    same-spelling declarations without exposing any theorem representation. *)
type symbol_view = { name : string; identity : int }

type type_view =
  | Type_variable_view of string
  | Type_application_view of symbol_view * Kernel_request.reference list

type term_view =
  | Variable_view of string * Kernel_request.reference
  | Constant_view of symbol_view * Kernel_request.reference
  | Application_view of Kernel_request.reference * Kernel_request.reference
  | Abstraction_view of Kernel_request.reference * Kernel_request.reference

type theorem_view = {
  context : Kernel_request.reference list;
  hypotheses : Kernel_request.reference list;
  conclusion : Kernel_request.reference;
  world : World.t;
}

type description = Type_view of type_view | Term_view of term_view | Theorem_view of theorem_view

val inspect : t -> Kernel_request.reference -> (description, error) result
(** Allocate references for an object's immediate children atomically. *)

val publish_type : t -> Kernel.simple_type -> (Kernel_request.reference, error) result

val publish_term : t -> Kernel.term -> (Kernel_request.reference, error) result

val publish_theorem : t -> Kernel.thm -> (Kernel_request.reference, error) result
(** Server-side insertion for context antiquotations. Foreign objects fail the
    same signature check as primitive results. These are not RPC payloads. *)
