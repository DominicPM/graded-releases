(** The refusal of what a reader wrote, as distinct from a defect.

    An exception is a refusal, a defect or control. A refusal says that the
    input cannot be accepted: the code that tried it reports it on the
    offending text, or tries something else. A defect is a fault of Graded
    itself, {!Internal_error.Violated} or any exception that is not a
    refusal, and a control exception carries cancellation or an exhausted
    resource to the code that started the work ({!Control_exception}). A
    handler that contains refusals catches neither of the others.

    Input is refused with {!Refused}, which is also the exception the kernel
    raises when a rule's condition does not hold ({!Kernel.Refused} is this
    exception under its declaring name), or with a narrower typed refusal
    that some layer declares for a refusal its own callers handle, such as
    {!Diagnostic.Rejected}, which knows its location, or
    {!Context_merge.Conflict}. In every layer a [Failure] is a defect, and
    an [Invalid_argument] says that a caller broke a precondition. A handler
    that contains refusals catches {!Refused}, and a boundary that reports
    a refusal of the reader's input reports every other exception as a
    fault of Graded. New code refuses with {!Refused} or a typed refusal of
    its own, never with [Failure], [Invalid_argument] or [Not_found]. *)

type origin = Kernel.origin = Kernel_condition | Grade_exceeded | Not_applicable | Fault
(** Where a refusal comes from ({!Kernel.origin}). A layer that tries
    something and falls back when it does not apply decides by the origin:
    a handler that recovers from {!Not_applicable} lets a kernel rejection
    or a fault pass on to the boundary that reports it. *)

exception Refused of {origin : origin; reason : string}
(** {!Kernel.Refused} under this layer's name. What a reader wrote cannot
    be accepted, a kernel rule's condition did not hold, a proof exceeded
    its goal's grade, or a proof procedure rejected its own certificate, and
    no narrower refusal applies: a case analysis that covers too little or
    too much, a malformed notation, a package whose laws do not have their
    declared shape, a tactic that does not apply to its goal. The reason says why, for the reader, usually
    after the name of the operation or package that refuses, as in
    ["changed: the goal is unchanged"]. *)

val refuse : string -> 'a
(** [refuse reason] raises {!Refused} with [reason] and origin
    {!Not_applicable}. *)

val refuse_as : origin -> string -> 'a
(** [refuse_as origin reason] raises {!Refused} with [reason] and [origin].
    A handler that restates a refusal under a new reason passes its origin
    on. *)
