(** The refusal of what a reader wrote, as distinct from a defect.

    An exception is a refusal, a defect or control. A refusal says that the
    input cannot be accepted: the code that tried it reports it on the
    offending text, or tries something else. A defect is a fault of Graded
    itself, {!Internal_error.Violated} or any exception that is not a
    refusal, and a control exception carries cancellation or an exhausted
    resource to the code that started the work ({!Control_exception}). A
    handler that contains refusals catches neither of the others.

    Input is refused with {!Refused}, or with the refusal of the layer that
    finds it: {!Kernel.Refused} when a kernel rule's condition does not
    hold, {!Diagnostic.Rejected} when the refusal knows its location, and
    the narrower exceptions that some modules declare for a refusal their
    own callers handle, such as {!Context_merge.Conflict}. The derived
    rules, the language and its registries, the tactics, the packages,
    automation and code generation refuse only so: in them a [Failure] is a
    defect, and an [Invalid_argument] says that a caller broke a
    precondition.

    The theory layer's declarations, structured proof checking and its
    methods, the frontend's documents, images and native mapping checks,
    and the rendering, embedded OCaml, editor workspace, research and kernel
    service code still refuse some input with [Failure]. So a handler that
    contains refusals catches [Failure], {!Kernel.Refused} and {!Refused}
    together, and every boundary that reports a [Failure] as a refusal of
    its input reports the other two as refusals too. New code refuses with
    {!Refused} or a typed refusal of its own, never with [Failure],
    [Invalid_argument] or [Not_found]. *)

exception Refused of string
(** What a reader wrote cannot be accepted, and no narrower refusal
    applies: a case analysis that covers too little or too much, a
    malformed notation, a package whose laws do not have their declared
    shape, a tactic that does not apply to its goal. The string says why,
    for the reader, usually after the name of the operation or package that
    refuses, as in ["changed: the goal is unchanged"]. *)

val refuse : string -> 'a
(** [refuse reason] raises {!Refused}. *)
