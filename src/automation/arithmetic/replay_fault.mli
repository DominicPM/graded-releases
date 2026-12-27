(** Faults of a proof procedure, and stale generated code, as distinct from
    its refusals.

    The arithmetic procedures refuse what they cannot decide with
    {!Refusal.Refused} of origin {!Refusal.Not_applicable}, an answer about
    the goal that a caller may meet by trying another method. A {e fault} is
    different: the procedure's own certificate or replay was rejected, as
    when a forged or malformed proposal names a hypothesis the replay does
    not have. The kernel's own refusal of a step is a {!Refusal.Refused} of
    origin {!Refusal.Kernel_condition}, and passes on as one. No other method
    stands in for a fault, and it is not an ordinary failure to prove.

    Generated code that the procedure was about to call may be {e stale}
    ({!Native_providers.stale}): the library's equations changed since it was
    exported. That is no fault of the procedure, but of the build, and the
    reader repairs it with the command the reason names. Within the
    procedure it is not a failed search either, which an exact and perhaps
    far slower one could stand in for.

    Within the procedure a fault and a stale export are each their own
    exception, so that its handlers that recover from refusals do not catch
    them, and nothing classifies one by the wording of its message. At the
    entry point of the procedure a fault becomes a refusal of origin
    {!Refusal.Fault}, which a handler that recovers from an inapplicable
    method does not catch, and a stale export an ordinary refusal of the
    goal, as every other method that calls generated code refuses one. *)

exception Fault of {source : string; detail : string}
(** A fault found by the procedure [source], with what went wrong. *)

exception Stale of {source : string; detail : string}
(** Generated code that the procedure [source] was about to call is stale,
    for the reason [detail], which names the command that regenerates it. *)

val fault : source:string -> ('a, unit, string, 'b) format4 -> 'a
(** [fault ~source "..."] raises {!Fault} with the formatted detail. *)

val stale : source:string -> string -> 'a
(** [stale ~source reason] raises {!Stale} with [reason] as its detail. *)

val confine : procedure:string -> (unit -> 'a) -> 'a
(** [confine ~procedure action] runs the entry point [action] of [procedure].
    A {!Fault} that reaches it is refused with origin {!Refusal.Fault}, and
    a {!Stale} with origin {!Refusal.Not_applicable}, under the message
    [procedure ^ ": " ^ detail] where [procedure] found it, and
    [procedure ^ ": " ^ source ^ ": " ^ detail] where a procedure it uses
    did. Every other exception passes unchanged. *)
