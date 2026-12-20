(** Hash tables keyed by terms up to structural equality ({!Kernel.term_equal}),
    hashed by {!Kernel.term_hash} in constant time per key. Terms that are
    alpha-equivalent but bind different names are different keys; use
    {!Term_map} to identify them. *)

include Hashtbl.S with type key = Kernel.term
