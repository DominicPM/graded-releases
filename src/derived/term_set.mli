(** Sets of terms ordered by {!Kernel.alpha_compare}, so that alpha-equivalent
    terms are one element: the identity of hypotheses and conclusions. *)

include Set.S with type elt = Kernel.term
