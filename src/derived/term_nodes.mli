(** Hash tables keyed by term nodes up to physical identity, hashed by
    {!Kernel.node_hash}, so that structurally equal copies built apart do
    not share a bucket.  A traversal that memoises in one visits each
    physically distinct node of a shared term once and gives every
    occurrence of a node the same result, so it preserves sharing. *)

include Hashtbl.S with type key = Kernel.term

val visit : (Kernel.term -> unit) -> Kernel.term list -> unit
(** Applies the function once to each physically distinct node of the terms,
    the terms themselves included, charging the current work budget a step
    for each node. *)
