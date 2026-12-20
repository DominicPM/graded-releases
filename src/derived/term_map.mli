(** Maps keyed by terms ordered by {!Kernel.alpha_compare}, so that
    alpha-equivalent terms are one key. *)

include Map.S with type key = Kernel.term
