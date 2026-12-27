(** A value computed on first use that any domain may force, at any time.

    A [Lazy.t] forced by one domain while another forces it raises
    [Lazy.Undefined] (or [CamlinternalLazy.Undefined]); a value of this type
    is instead computed by whichever domains force it before one has
    finished, and the first result stored is the one every force returns
    from then on. The computation must therefore be repeatable: pure, or at
    least giving equal results, and cheap enough to run twice now and then.
    Physical equality is preserved: every force after the first store returns
    the same value. *)

type 'a t

val make : (unit -> 'a) -> 'a t
(** [make compute] is a value that [compute ()] gives when first forced. *)

val force : 'a t -> 'a
(** The value, computing it first if no domain has stored it yet. An
    exception [compute] raises propagates and stores nothing, so that a
    later force computes again, unlike a [Lazy.t], which raises the same
    exception ever after. *)
