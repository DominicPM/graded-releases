(** Faults of Graded itself, as distinct from refusals of its input.

    Input that Graded refuses is reported where it is found, by one of the
    refusals {!Refusal} describes, which the layer's handlers turn into a
    diagnostic on the offending text. A state that the code's own
    invariants rule out is different. It is a defect, and no handler that
    contains refusals may mistake it for one, so it raises {!Violated},
    which no such handler catches.

    Each entry point has one top-level boundary that reports {!Violated},
    and any other exception that is neither a refusal it expects nor a
    control exception, as an internal error under {!code} with the text
    {!describe} gives:
    - the command-line tools, in [Runtime_options.main];
    - the language server's message and check handlers;
    - the MCP tool-call path, as a failed tool result;
    - the kernel service's operations and requests.

    A control exception ({!Control_exception.is_control}) is never reported
    as an internal error. The command-line tools and the kernel service let
    every one propagate. The language server's checks and requests and the
    MCP tool calls and jobs, each serving one document or one call, confine
    an exhausted resource, memory among them, as a limit reached under its
    own code ({!Control_exception.exhaustion}), and let [Cancelled] and
    [Sys.Break] propagate. *)

exception Violated of string
(** An internal invariant does not hold. The string says what went wrong,
    as a lower-case sentence fragment, such as ["the mathematical grammar
    produced an invalid syntax tree"]. *)

val violated : string -> 'a
(** [violated fault] raises [Violated fault]. *)

val expected : string -> 'a option -> 'a
(** [expected what option] is the value [option] holds, where an invariant
    guarantees one; otherwise [violated (what ^ " is absent")]. Prefer a
    pattern match or a type that rules the case out wherever the invariant
    can be stated so. *)

val head : 'a list -> 'a
(** The first element of a list an invariant guarantees is not empty. *)

val tail : 'a list -> 'a list
(** All but the first element of a list an invariant guarantees is not
    empty. *)

val nth : 'a list -> int -> 'a
(** [nth list index] is the element at [index], which an invariant guarantees
    is within [list]. A position that is computed from another list of the
    same shape is the usual case; a failure names the broken invariant
    rather than raising the bare [Failure] that [List.nth] does. *)

val code : string
(** ["internal.exception"]: the stable code under which every boundary
    reports an internal error. *)

val describe : exn -> string
(** The text a boundary reports for an exception it treats as an internal
    error: [internal invariant violated: fault] for [Violated fault], the
    reason of a refusal of origin {!Refusal.Fault}, and
    [Printexc.to_string]'s text for any other exception. *)
