(** Constructive transport of relational content graphs, including graphs
    whose element or position types may be empty. *)
val reindex : Kernel.term -> Kernel.term -> Kernel.term
(** Precompose a graph's position argument with a supplied index map. Both
    position types may be empty; no value is selected or transported. *)

val transport : Kernel.term -> Kernel.term -> Kernel.term
(** [transport f graph] relates a position to [f x] for every [x] stored there. *)

val extensionality : Kernel.term -> Kernel.term -> Kernel.thm -> Kernel.thm
(** [extensionality position element point] turns [point : ⊢ left position element = right position element],
    with [position] and [element] free in no hypothesis, into [⊢ left = right]. *)

val reindex_transport : Kernel.term -> Kernel.term -> Kernel.term -> Kernel.thm
(** Reindexing positions commutes with transporting stored values. The checked
    equality treats the entire graph abstractly, including empty index types. *)

val identity : Kernel.term -> Kernel.thm
(** Transporting a graph by the identity preserves the entire graph. *)

val composition : Kernel.term -> Kernel.term -> Kernel.term -> Kernel.thm
(** [composition f g graph] identifies successive transport by [f] then [g]
    with transport by their composite. The proof treats the original graph
    abstractly and therefore does not unfold its representation. *)

val bind : Kernel.term -> Kernel.term -> Kernel.term
(** Substitute inner content graphs for the values of an outer graph. Outer
    and inner positions remain separate curried arguments. *)

val transport_outer : Kernel.term -> Kernel.term -> Kernel.term -> Kernel.thm
(** Transporting outer values by [f] before substitution equals substituting
    the inner family at [f value]. Both position types may be empty. *)

val transport_inner : Kernel.term -> Kernel.term -> Kernel.term -> Kernel.thm
(** Transporting every inner graph by [f] equals transporting the substituted
    graph, at every outer position. No contents are selected at disabled slots. *)

val congruent_transport : Kernel.term -> Kernel.term -> Kernel.term -> Kernel.term -> Kernel.thm
(** [congruent_transport f left g right] proves that the transported graphs
    agree whenever their enabled domains agree and every pair of contents at
    the same position has equal images under [f] and [g]. Neither graph needs
    to be total or functional; all position and content types may be empty. *)
