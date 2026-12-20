(** Cooperative work limits for kernel operations, documented in
    [src/trusted/work_budget.mli].  It is compiled separately, in the library
    [graded_trusted]; this module binds it, with every type equal to the
    original.

    The untrusted facade guards [with_limit]'s poll callback. Non-control faults are
    transported through nested proof/diagnostic handlers and unwrapped only by
    that actual owner after the underlying scope has cleaned up. Every counter,
    scope and exception identity remains the trusted implementation's own.
    Existing control exceptions propagate immediately, preserving in-scope
    cancellation/resource recovery rather than delaying them until exit.
    No callback, source or request graph is stored in the owner marker. *)

include module type of struct include Graded_trusted.Work_budget end

val with_limit :
  steps:int -> ?poll_every:int -> ?observe:(unit -> unit) -> ?leave:(unit -> unit) ->
  poll:(unit -> unit) -> (unit -> 'a) -> 'a
(** The trusted [with_limit], with its callbacks guarded as above. [leave],
    guarded in the same way, runs whenever an uncharged section within the
    scope ({!uncharged}) returns. The trusted observation of a section
    starts its cadence afresh, so without [leave] a series of short sections
    could each end before it observes; with it, a scope observes at least
    once per section. *)

val uncharged : (unit -> 'a) -> 'a
(** The trusted [uncharged]; then, once [action] has returned, the [leave]
    callbacks of the scopes open around it, innermost first. A section that
    raises runs none of them. *)
