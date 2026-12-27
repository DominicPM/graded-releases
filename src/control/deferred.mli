(** Values computed on first use and then kept, safely for every domain that
    shares them.

    A plain [lazy] value is not: OCaml raises [CamlinternalLazy.Undefined]
    in a domain that forces it while another domain is forcing it. A law
    schema at module level, or a value kept in a theory, is shared by the
    domains that check theories in parallel, so it is deferred here instead.
    The first domain to ask computes the value, holding no lock; the others
    wait for it, still observing their own cancellation, and then read it
    without locking. A domain that is itself computing a deferred value
    computes a missing one rather than wait for another domain, which might
    be waiting for it in turn; the first value kept is the one every domain
    reads. Once computed, a deferred value keeps only the value, so that it
    compares and marshals as a forced lazy value does; until then it holds
    its computation. *)

type 'a t

val defer : (unit -> 'a) -> 'a t
(** [defer compute]: the value [compute ()], computed when first forced. *)

val settled : 'a -> 'a t
(** A value already computed. *)

val peek : 'a t -> 'a option
(** The value, if a domain has computed it, without computing it. *)

val force : 'a t -> 'a
(** The value, computed now if no domain has computed it yet. The
    computation charges no work to the scopes open where it is forced
    ({!Work_budget.uncharged}): the value is shared by every proof and
    domain that reads it, so the work a proof is charged must not depend
    on whether some earlier proof, perhaps of another theory, forced it
    first. The scopes that observe cancellation, or a deadline through it,
    still poll at their cadence within the computation, and a scope it
    opens itself is bounded as ever. A computation that raises keeps
    nothing, so that one stopped by cancellation is tried again in full
    when next forced. A computation that forces its own value raises
    [Lazy.Undefined], as a lazy value's does. A domain waiting for
    another's computation charges no work either, and polls the same way. *)
