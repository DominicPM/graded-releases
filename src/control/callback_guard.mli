(** Preserve a callback exception and its backtrace across diagnostic handlers. *)
exception Raised of exn * Printexc.raw_backtrace

type poll_owner

val poll_owner : unit -> poll_owner
(** A fresh physical scope marker containing no callback or request data. *)

exception Poll_failure of poll_owner * exn * Printexc.raw_backtrace
(** Private transport for a work poll fault. Only its owning work scope unwraps
    it after cleanup; intermediate failure/diagnostic handlers must propagate. *)

val wrap : ('a -> 'b) -> 'a -> 'b
(** Wrap a callback exception and its original backtrace. *)

val protect : ('a -> 'b) -> (('a -> 'b) -> 'c) -> 'c
(** [protect callback action] gives [action] a guarded callback. Exceptions
    raised by that callback propagate unchanged after [action]'s handlers. *)

val protect_option : ('a -> 'b) option -> (('a -> 'b) option -> 'c) -> 'c
(** Guard a callback when present, preserving [None] otherwise. *)

type scope = {wrap : 'a 'b. ('a -> 'b) -> 'a -> 'b}
(** A group of callback guards sharing one lexical owner. *)

val scoped : (scope -> 'a) -> 'a
(** Guard related callbacks with [scope.wrap] inside the action. A fresh local
    exception identifies this invocation; only this owner unwraps its faults.
    Nested guards never expose an ancestor's callback failure to intermediate
    ordinary-refusal handlers. Poll-fault ownership is preserved unchanged.
    The scope and guarded callbacks must not escape the action or enter caches;
    no global registry or request state is installed. This ownership contract
    differs from the legacy unowned {!wrap}/{!protect} transport. *)
