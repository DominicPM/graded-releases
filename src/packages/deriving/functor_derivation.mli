(** The structural operations of a parametric datatype: its map, its
    membership and universal predicates, and its relator.

    Four handlers, one for each operation, each reached through a
    [derivation] declaration. At a datatype [T], they define by structural
    recursion on the constructors

    - [T.map f₁ … fₖ], which applies [fᵢ] to every element of the [i]-th
      live parameter and keeps every other field;
    - [T.member y t], which holds when [y] is such an element of [t];
    - [T.every P t], which holds when [P] holds of every such element;
    - [T.related R₁ … Rₖ s t], which relates two values of the same shape
      whose elements are related by the [Rᵢ] and whose other fields are
      equal, analysing [t] with [T.case].

    A parameter is {e live} when every occurrence of it in a field is
    covariant: the field is the parameter, the codomain of a function type
    whose domain does not mention it, a component of the Prelude's
    product, or a type with a certified container in the parameter, built
    from it by types with registered container interfaces, products and
    function spaces, as [list α] and [list (list α)] are, whose map applies
    its function to whole stored values. Such a field is mapped, tested and
    related by the public operations of its container, as [map f l],
    [member y l], [all P l] and [related R l l'] for a list [l], and the
    laws are proved through the container's laws, as for a datatype stored
    in one. When deriving [map] alone, a parameter may also occur under a
    chain of unary datatypes whose structural maps have already been
    derived or adopted. Their identity and composition laws justify the
    composite map. A parameter occurring in a function's domain or under a
    type constructor without a suitable map stays fixed. A
    datatype without a live parameter is refused. With one live parameter
    the membership and universal operations are [T.member] and [T.every];
    with several, they are [T.member₁], [T.member₂], … and [T.every₁], …,
    one for each live parameter in declared order, while [T.map] and
    [T.related] take one function or relation for each.

    Each derivation publishes its operation's equations as [simps], which
    join the simplifier, and the laws relating it to itself and to the
    operations derived at the datatype before it. A law relating two
    operations is made by whichever of the two derivations comes second:

    - map: [map_identity] (simplification), of the vocabulary's identity
      and of [λx. x], [map_compose];
    - map and member: [member_map] (simplification), [map_congruence],
      stated [s = t ⇒ (∀x. member x t ⇒ f x = g x) ⇒ map f s = map g t]
      in the form of a congruence rule, which a proof cites with [cong:]
      for the simplifier to rewrite the function a map applies under the
      assumption that its argument is a member, but which is not
      registered as one;
    - every and member: [every_member];
    - related: [related_equal] (simplification), [related_mono],
      [related_converse], [related_compose];
    - map and related: [related_map_left], [related_map_right];
    - member and related: [related_refl], [related_member].

    Every law is proved by induction on the datatype, with case analysis of
    the further values it relates, simplification with the operations'
    equations, [T.case], [T.injective] and [T.distinct], the rules of the
    registered vocabulary and the Prelude's product laws, and the
    reasoner's search, within the grade the request allows; it holds at
    grade [I] when the equations and vocabulary it is proved from do. The
    restated equations of an operation defined through a container's map
    are proved within that grade too. The laws stated with
    composition, identity and converse use the vocabulary the [derivation]
    declaration supplies, checked by shape.

    A request may instead adopt an existing operation, binding it to the
    derivation's name with the facts that define it. Each equation the
    derivation would define is then proved of the adopted operation, by case
    analysis of its trailing arguments and simplification with the cited
    facts, before the laws are proved of it; no [simps] are published, and
    the operation keeps its own name. With several live parameters,
    membership and the universal predicate are not adopted.

    Once all four operations are made, when the datatype has one live
    parameter, the last of the four derivations registers them with the
    codata package as the datatype's container interface. The package recertifies the map and the relator
    from their equations and checks the membership and universal predicate
    against the values the container stores, by induction, so that
    codatatypes may observe the datatype. *)

module Map : Derivation_handler.S
(** [structural_map]: the roles [identity], a function [α → α], and
    [compose], a function [(β → γ) → (α → β) → α → γ], with facts that
    rewrite [identity x] to [x] and [compose g f x] to [g (f x)]. *)

module Member : Derivation_handler.S
(** [structural_member]: no roles. *)

module Every : Derivation_handler.S
(** [structural_every]: no roles. *)

module Related : Derivation_handler.S
(** [structural_related]: the roles [identity], a relation of type
    [α → α → prop], [compose], of type
    [(α → β → prop) → (β → γ → prop) → α → γ → prop], and [converse], of
    type [(α → β → prop) → β → α → prop], with facts that rewrite
    [identity x x'] to [x = x'], [compose R S x z] to [∃y. R x y ∧ S y z]
    and [converse R y x] to [R x y]. *)

(** {1 Comprehensions}

    A comprehension [{v : H β | P v}] of a type [H β] with a certified
    container in [β] is itself a container when [P] is invariant under the
    map of [H]: [∀f v. P (map f v) = P v]. It has no constructors, so its
    map, membership, universal predicate and relation lift are adopted
    together, each checked by the container package to be the host's
    public operation at the representation, and the request proves the
    invariance after [by]. *)

val comprehension_obligation :
  resolve:(hole:Kernel.simple_type -> Kernel.simple_type -> Kernel.term) -> Subtype.t -> map:Kernel.term -> Kernel.term
(** [comprehension_obligation ~resolve subtype ~map] states the invariance a
    request adopting [map] at the comprehension [subtype] proves:
    [∀f value. P (map_H f value) = P value], with [map_H] the host's public
    map, which [resolve ~hole host] gives for the host type [host] in the
    live parameter [hole], the parameter [map] changes. *)

val comprehension :
  name:Ident.t -> register_container:(name:Ident.t -> Container_interface_spec.t -> facts:Kernel.thm list -> unit) option ->
  invariance:Kernel.thm option -> facts:Kernel.thm list ->
  container_operations:(Container_interface_registry.kind * Kernel.term) list ->
  (Derivation_registry.registration * Kernel.term option) list ->
  (Derivation_registry.registration * Derivation_handler.product) list
(** [comprehension ~name ~register_container ~invariance ~facts ~container_operations requested]
    makes the derivations [requested] at the comprehension type [name],
    each with the operation the request adopts for it: the map, membership,
    universal predicate and relation lift derivations, all four, each
    adopted, registering the comprehension's container interface from
    [facts] and the proof of [invariance]. Anything else is refused. *)
