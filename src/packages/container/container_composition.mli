(** Substitution of one certified container into another. *)
type prepared = private {
  outer : Container.t;
  inner : Container.t;
  presentation : Container.presentation;
  obligations : Container.prepared;
  admissibility : Kernel.thm;
  computation : Kernel.thm;
  outer_mapping : Container_map.t;
}

val prepare : tuple:(module Tuple.S) -> Kernel.signature ->
  outer:Container.t -> mapping:Container_map.t -> inner:Container.t -> prepared
(** Build the composite shape and content graphs, proving their admissibility.
    Positions pair an outer position with an inner one. No value is selected
    from a disabled outer or inner position. Representability remains an
    explicit obligation, so this result is not itself a container certificate. *)

val mapping_shape : prepared -> inner:Container_map.t -> Kernel.thm
(** Mapping every inner value by its checked map preserves the composite
    shape. The proof composes the outer functor law with the inner map's shape
    equation; source and target element types remain independent. *)

val mapping_contents : tuple:(module Tuple.S) -> prepared -> inner:Container_map.t -> Kernel.thm
(** Componentwise mapping transports precisely the composite content graph.
    Outer and inner graph substitution commute with transport, without
    unfolding their representations or selecting contents at disabled slots. *)

val mapping_equation : tuple:(module Tuple.S) -> prepared -> container:Container.t ->
  mapping:Container_map.t -> inner:Container_map.t -> Kernel.thm
(** The certified composite map equals the outer map applied to the inner map.
    [container] is the composite certificate and [mapping] its derived map.
    Equality follows from their exact checked shape and content equations. *)

val member_equation : tuple:(module Tuple.S) -> prepared -> Kernel.thm
(** [⊢ ∀y value. member y value = ∃nested. member_outer nested value ∧
    member_inner y nested]: the composite stores exactly the elements stored
    by the nested values its outer layer stores, with membership stated by
    {!Container.member} at the composite, the outer layer at the inner value
    type, and the inner layer. *)

val relation_preserves : tuple:(module Tuple.S) -> ?target:Kernel.simple_type -> prepared -> Kernel.thm
(** Lifting the inner container relation through the outer container implies
    the composite container relation. Enabled outer fibres supply precisely
    the matching inner shapes and related contents, including empty slots.
    The relation may be heterogeneous, from the inner parameter to [target]
    (by default the inner parameter itself), the right value then being the
    composite at [target]. *)

val relation_reflects : tuple:(module Tuple.S) -> ?target:Kernel.simple_type -> prepared -> Kernel.thm
(** The converse of {!relation_preserves}: [⊢ ∀R left right. related R left
    right ⇒ related_outer (λu w. related_inner R u w) left right], stated
    with {!Container.related_between} as {!relation_preserves} states its
    premise. Equal composite shapes are equal maps of the inner shape over
    the outer value, which keep its outer shape and store the inner shapes;
    the inner values at an outer position thus have equal shapes by the
    functionality of the mapped shapes, and their contents at matching
    inner positions are matching composite contents. *)

val fibre_realisation : tuple:(module Tuple.S) -> prepared -> Kernel.thm
(** Any enabled outer content of an admissible composite graph has a unique
    inner realisation with precisely that shape and its restricted graph.
    The theorem remains conditional on outer membership; disabled positions
    do not receive arbitrary inner values. *)

val outer_realisation : tuple:(module Tuple.S) -> prepared -> Kernel.thm
(** Reassemble the uniquely realised enabled fibres into a unique outer
    value. Its outer shape agrees with the supplied composite shape, and
    its content graph contains precisely the corresponding inner realisations. *)

val reconstruction_shape : tuple:(module Tuple.S) -> prepared -> Kernel.thm
(** Reassembled outer values have exactly the supplied composite shape.
    Inner shape witnesses are transported through the checked outer map. *)

val reconstruction_contents : tuple:(module Tuple.S) -> prepared -> Kernel.thm
(** Reassembled outer values have exactly the supplied composite content graph,
    including the absence of contents at every disabled position. *)

val source_fibres : tuple:(module Tuple.S) -> prepared -> Kernel.thm
(** Each actual outer content has its observed inner shape and exactly the
    corresponding restricted composite graph. This direction requires no
    separate graph-admissibility assumption. *)

val reconstruction_complete : tuple:(module Tuple.S) -> prepared -> Kernel.thm
(** Every composite value has precisely the outer shape and reconstructing
    graph used by outer_realisation. No additional admissibility premise or
    choice principle is needed in this inverse direction. *)

val certify : tuple:(module Tuple.S) -> Kernel.signature -> prepared -> Container.t
(** Prove unique realisation of every admissible composite graph, then validate
    the full certificate against its exact prepared obligations. The proof
    transports unique outer realisation through both reconstruction directions;
    it uses no unrestricted choice or inhabitance assumption. *)
