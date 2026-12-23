(** Faults of a proof procedure, as distinct from its refusals.

    The arithmetic procedures refuse what they cannot decide with
    {!Refusal.Refused}, an answer about the goal that a caller may meet by
    trying another method. A {e fault} is different: the procedure's own
    certificate or replay was rejected, as when a forged or malformed proposal
    names a hypothesis the replay does not have, or the generated code it was
    about to call is stale ({!Native_providers.stale}). The kernel's own refusal of a
    step is a {!Refusal.Refused} like the procedure's, and the procedure
    reports it as one. No other method stands in for a fault, and it is not
    an ordinary failure to prove. A fault is its own exception, so that
    nothing classifies one by the wording of its message: handlers that recover
    from refusals do not catch it, and it reaches the entry point of the
    procedure, which reports it as a refusal under the procedure's name. *)

exception Fault of {source : string; detail : string}
(** A fault found by the procedure [source], with what went wrong. *)

val fault : source:string -> ('a, unit, string, 'b) format4 -> 'a
(** [fault ~source "..."] raises {!Fault} with the formatted detail. *)

val refusal : procedure:string -> exn -> string option
(** [refusal ~procedure fault] is the message under which the procedure that
    the caller names refuses a {!Fault}: [procedure ^ ": " ^ detail] where
    [procedure] found it, and [procedure ^ ": " ^ source ^ ": " ^ detail] where
    a procedure it uses did. [None] for any other exception. *)

val confine : procedure:string -> (unit -> 'a) -> 'a
(** [confine ~procedure action] runs the entry point [action] of [procedure]
    and refuses ({!Refusal.refuse}) with {!refusal}'s message a {!Fault} that
    reaches it. Every other exception passes unchanged. *)
