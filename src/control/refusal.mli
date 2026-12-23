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

exception Refused of string
(** What a reader wrote cannot be accepted, or a kernel rule's condition did
    not hold, and no narrower refusal applies: a case analysis that covers too little or too much, a
    malformed notation, a package whose laws do not have their declared
    shape, a tactic that does not apply to its goal. The string says why,
    for the reader, usually after the name of the operation or package that
    refuses, as in ["changed: the goal is unchanged"]. *)

val refuse : string -> 'a
(** [refuse reason] raises {!Refused}. *)
