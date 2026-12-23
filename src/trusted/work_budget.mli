(** Cooperative limits for host computations over kernel objects. Counters are
    local to an OCaml domain and a dynamic scope; immutable proofs never retain
    them. Exhaustion can only abort a computation, not construct a proof. *)

exception Exhausted

val with_limit :
  steps:int -> ?poll_every:int -> ?observe:(unit -> unit) -> poll:(unit -> unit) -> (unit -> 'a) -> 'a
(** Run with at most [steps] work charges, the entry into the scope being
    the first of them: [with_limit ~steps:n] charges one unit as it starts,
    to the new scope and to its parents, and polls on it as any charge does,
    so [action] may charge [n - 1] units more and the next raises
    {!Exhausted}.  With [~steps:1] the first charge [action] makes is
    already one too many.  [poll] may raise to cancel or enforce
    a deadline. It runs once every [poll_every] charges (by default every
    charge, so a client may meter work exactly by polling) and on the charge
    that exhausts the budget. [observe], which may raise as [poll] does,
    runs at the same cadence over work that charges nothing
    ({!uncharged}), so that a scope that watches for cancellation notices
    it there too, including in nested uncharged work. It is not called
    for charged work.
    Nested scopes also charge and poll their parents. All scopes are restored
    on normal return and on exceptions. *)

val step : unit -> unit
(** Charge one unit to every active scope, each polling at its own cadence.
    With no scope, do nothing. *)

val active : unit -> bool
(** Whether the current domain has a bounded computation in progress. *)

val measured : (unit -> 'a) -> 'a * int
(** [measured action] is [action ()] with the number of charges it made,
    which are charged to the active scopes as ever, and counted even where
    no scope is active. A cache that keeps a result records its cost so,
    and charges it again with {!charge} wherever it reuses the result: the
    budget decides whether a proof succeeds, so a computation must be
    charged alike whether a cache answers it or not, and what a cache holds
    depends on what was asked before and on what a collection dropped. *)

val uncharged : (unit -> 'a) -> 'a
(** [uncharged action] is [action ()] charging no scope: for what a cache
    keeps of a theory's declarations, such as its joined ancestry or its
    notation tables, which are a function of the theory alone and not of
    the proof whose budget happens to be active when they are first
    wanted. The active scopes' observations still run at their cadence
    ({!with_limit}), so cancellation is noticed within [action]. Scopes
    opened within [action] are bounded as ever. *)

val charge : int -> unit
(** [charge n] charges [n] units, as [n] calls of {!step} do. *)
