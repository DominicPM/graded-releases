(** Maximal sharing of terms.

    The traversals that memoise by physical node ({!Term_nodes}, and the
    kernel's own tables) hash a node by its structure but compare nodes
    physically, so every physically distinct copy of one structure falls into
    the same bucket. A term built afresh at each occurrence, as an elaborated
    chain of string comparisons spells each character of each literal anew,
    then costs those traversals time quadratic in the number of copies.
    Sharing the copies first makes structurally equal subterms one node, so
    a bucket holds only terms of different structure that happen to hash
    alike. Sharing changes no term: the result is {!Kernel.term_equal} to
    the input. *)

open Kernel

type t
(** A table of canonical nodes, one for each structure met so far. *)

val create : unit -> t

val term : t -> term -> term
(** [term table tm] is [tm] with every subterm replaced by the canonical node
    of its structure, entered into [table] where it is new. Subterms that
    already are canonical are kept as they are, and a subterm whose parts
    are unchanged is not rebuilt, so the work is linear in the size of [tm]
    as a tree, with each subterm found in the table compared once. Charges
    the work budget once per node. *)
