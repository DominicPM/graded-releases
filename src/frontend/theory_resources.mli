(** Explicit source requests for a theory's independent search allowance. *)

val maximum_steps : int
(** The ceiling on one source theory's planned search steps: 100 million. *)

val source_steps : control:Search_control.t -> Theory_syntax.t -> int
(** The default allowance for each declaration whose checking may search,
    every command but an import, a heading, a change of scope or context
    and the registration of a method or of OCaml code, and for at least one,
    so that a long theory of cheap proofs is not refused late, on whichever
    declaration happens to spend its last step; plus the saturating sum of
    the work that valid calls in local proofs and method definitions
    explicitly request ({!Proof_method.requested_work}), such as
    [smt (work n)] and [compute (limit n)]; all capped by {!maximum_steps}.
    The counter is still the theory's: a declaration may spend what others
    leave. Each method's own option
    reader decides what a call requests. Invalid calls add nothing and are
    diagnosed by ordinary method checking.

    This plans the source scheduler's independent soft counter before work
    starts. It neither resets an active caller nor changes cancellation,
    memory admission or ancestor hard work budgets. Imported macro bodies and
    repeated executions do not multiply the lexical allowance. The scan is
    iterative, charges current work and polls [control]; no source or request
    is retained. *)
