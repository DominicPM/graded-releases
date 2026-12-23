(** Maximal sharing of terms.

    The traversals that memoise by physical node ({!Term_nodes}, and the
    kernel's own tables) hash a compound node by its identity and compare
    nodes physically, so each physically distinct copy of one structure is
    visited, and kept in the memo, on its own.  A term built afresh at each
    occurrence, as an elaborated chain of string comparisons spells each
    character of each literal anew, is then traversed once for every copy
    and not once for every structure, and its size as a graph is its size as
    a tree.  Sharing the copies first makes structurally equal subterms one
    node, so that those traversals visit each structure once.  This changes
    the cost of later traversals and the memory a term holds, never a
    result: the sharing is {!Kernel.term_equal} to the input, and it is
    no inference. *)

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
