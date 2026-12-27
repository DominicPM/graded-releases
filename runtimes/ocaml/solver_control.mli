(** Scoped work control for generated native solvers. This module carries no
    proof authority: native answers must still be checked by the prover. *)

val batch : int
(** The number of steps, 64, that {!step} counts before charging them
    together. *)

val with_charge : ?note:(string -> unit) -> charge:(int -> unit) -> (unit -> 'a) -> 'a
(** Run under an explicitly supplied work hook, and an observer [note] of
    what the work reports through {!note}, by default none. [charge n] receives the [n]
    steps counted since the scope last charged: {!step} charges each full
    {!batch}, and the scope charges any remainder as it exits, so every step is
    charged exactly once, at most [batch - 1] steps after it was counted.
    Exceptions from [charge] propagate unchanged, except that after a failed
    action the action's own exception propagates instead of the remainder's,
    with the action's backtrace.
    A nested scope charges its caller's hook and then its own, with steps
    counted in its own batches, and reports to its own observer and then
    its caller's: so a callee can neither reset nor escape its caller's
    budget, and its own bound and deadline hold within it. On exit the
    caller's scope is in force again. The scope is domain-local, is not inherited by another
    domain, and is restored on every exit, before exception bookkeeping and the
    final charge; no completed invocation retains its request's callback,
    including resource-exhaustion exits. *)

val unbudgeted : (unit -> 'a) -> 'a
(** Run generated code that has no budget of its own, such as building a
    problem's data: [with_charge ~charge:ignore], so that its steps are
    charged to an enclosing scope's hook where there is one and to nothing
    otherwise. *)

val step : unit -> unit
(** Count one step in the current scope, charging the scope's hook once a
    batch is full. Refuses with [Invalid_argument] outside a scope, rather than
    running unbounded.

    A step finds its scope without a domain-local lookup, through one entry
    that every domain reads and writes without synchronisation. The entry is
    immutable, and it names the domain that installed it by that domain's
    local-state array, which it keeps alive; a domain counts in an entry's
    scope only when that array is its own, and otherwise looks up its own
    scope and publishes it. So a domain never counts in another domain's
    scope, however the domains interleave. *)

val note : string -> unit
(** Report a line about the work of the current scope, such as which way a
    search went, to the scope's observer. Outside a scope it does nothing.
    A note is for a reader, never an answer: nothing may depend on it. *)

val charge : int -> unit
(** [charge n] counts [n] steps in the current scope at once, for work whose
    cost grows with its data rather than with the program's loops, such as
    exact arithmetic on large numbers: the scope's hook is charged once the
    count reaches a {!batch}, with every step counted so far. Outside a scope
    it does nothing, unlike {!step}: the exact arithmetic that charges by
    size also serves the prover outside any solver, where its own limits
    bound it. [charge 0] does nothing; a negative [n] is refused with
    [Invalid_argument]. A charge finds its scope as {!step} does. *)

(** {1 Counting a step inline}

    Generated code may count a step itself instead of calling {!step}, under
    the following contract, which an export selects with the OCaml option
    [step_inline = "scope-counter"]. Read the entry [!current]; if its
    [owner] is [domain_state ()] and its counter's [pending] plus one is
    below {!batch}, store that sum in [pending]; otherwise call {!step}.
    This counts exactly what the call would have: {!step} counts in the
    entry's scope only when the entry's owner is the calling domain's own
    local-state array, adds the step to the same counter, and charges the
    scope's hook when the batch is full, which the inline count leaves to
    it. Code under the contract only reads [current], [owner] and
    [counter], and writes [pending] only so; nothing else outside this
    module writes either. *)

type counter = { mutable pending : int }
(** The steps that a scope has counted and not yet charged. *)

type scope
(** A work-control scope. *)

type entry = private { owner : Obj.t; counter : counter; scope : scope }
(** A scope, with the local-state array of the domain that installed it and
    the scope's counter, which every entry of the scope shares. *)

val current : entry ref
(** The entry that a domain used most recently; see {!step}. *)

external domain_state : unit -> Obj.t = "%dls_get"
(** The calling domain's local-state array, which an entry's [owner] is
    exactly when the entry is that domain's: OCaml 5's [%dls_get]
    primitive, the one [Domain.DLS] reads, inlined at every use. Flambda
    takes the primitive to read no mutable state and may move a read to
    its use, past a growth of the array, so a caller compares the array
    where it reads it. *)
