(** Certified one-layer functors and their source-facing relation lifts, shared by
    codata observations and the datatype interfaces they consume. *)

type t = private {
  container : Container.t;
  mapping : Container_map.t;
  map_equations : Kernel.thm list;
  unfold_rules : Kernel.thm list;
      (** Canonical scalar, pointwise and constructor reductions; abstract
          product and composite maps stay intact for their certified graph equations. *)
  rules : Kernel.thm list;
      (** Checked rules that compute the layer's map and relation lift, and
          its components', with the facts they are stated through and its
          container's operations on constructors: what a proof through the
          layer, as a compatibility proof of a datatype storing it, rewrites
          with. They are not simplification rules. *)
  observation_rules : Kernel.thm list;
      (** The equations of the maps and relation lifts made for this layer
          and its components: the identity, constant, function, product and
          composite maps, and the map and relation lift of a datatype
          without a registered interface. A codatatype observing through the
          layer publishes them as simplification rules, so that an
          observation of an unfolding computes. A registered interface's
          equations belong to the theory that registered it, and the
          definitions they are stated through, such as an eliminator, to
          their own theories, so neither is among them; nor are the
          container's shape, contents and position equations. *)
  lifting : Kernel.term;
  preserves : Kernel.thm;
  components : t list;
  constructors : Kernel.term list;
  every : Kernel.term;
      (** [(α → prop) → F α → prop], beta-normal: [λP x. P x] for the
          identity, [λP value. ⊤] for a fixed field, [λP g. ∀i. every_inner P (g i)]
          for a function, the conjunction of the factors for a product,
          [λP value. every_outer (every_inner P) value] for a composite, and
          the eliminator applied to constructor-wise conjunctions of the live
          fields for a finite datatype layer. A registered layer uses its
          public universal predicate; polynomial and unregistered recursive
          layers, which have none, state {!Container.every}. *)
  every_law : Kernel.thm;
      (** [⊢ ∀P value. every P value = Container.every c P value], applying
          [every] and the container's operations without beta reduction. *)
  member : Kernel.term;
      (** [α → F α → prop], beta-normal and formed as [every]: [λy x. y = x],
          [λy value. ⊥], [λy g. ∃i. member_inner y (g i)], the disjunction of
          the factors, [λy value. ∃nested. member_outer nested value ∧
          member_inner y nested], or the eliminator applied to
          constructor-wise disjunctions of [y = field]. *)
  member_law : Kernel.thm;
      (** [⊢ ∀y value. member y value = Container.member c y value]. *)
  every_rules : Kernel.thm list;
      (** The eliminator equations at [prop] that compute [every] and
          [member] on constructors, collected from every component. *)
  relation : (Kernel.term * Kernel.thm, string) result Deferred.t;
      (** The exact relation lift from the live parameter [α] to the map's
          target parameter [β], [(α → β → prop) → F α → F β → prop], with
          its law [⊢ ∀R left right. relation R left right = Container.related
          c R left right]: [λR x y. R x y] for the identity, [λR x y. x = y]
          for a fixed field, pointwise for a function, componentwise for a
          product, a registered datatype's public lift, proved exact by
          {!Container_recursive_datatype.relation_equivalence}, or, where
          its fields hold the parameter indirectly, by
          {!Container_compatibility.relation} from its fields' exact
          lifts, and for a
          composite the outer lift through the inner one, exact by
          {!Container_composition.relation_preserves} and its converse
          {!Container_composition.relation_reflects}. [Error] says why no
          lift is proved exact, as for comprehensions and the internal
          relators of unregistered datatype layers, or where a registered
          lift's proof fails, as a clause to follow a colon: [lifting] then
          only implies the container's relation. It is established on
          first use, as only a datatype stored in the layer relates through
          it, and a registered datatype's proof is a search. *)
}

type aggregate = private {
  container : Container.t;
  mapping : Container_map.t;
  equations : Kernel.thm list;
  related_equations : Kernel.thm list;
      (** {!Container_product.related_equation} for each product formed, at
          the target parameter of its map. *)
  member_equations : Kernel.thm list;
      (** {!Container_product.member_equation} for each product formed. *)
  tuple_equations : Kernel.thm list;
      (** Decompose only the observation tuple, preserving its factor maps. *)
}

(** {1 Public forms} *)

val public_map : t -> Kernel.term * Kernel.thm
(** The layer's map in public form, [map], with its law
    [⊢ ∀f value. map f value = mapping f value]: its map at a variable
    function and value, unfolded by the layer's own rules and map equations,
    also where an inner map is passed unapplied to an outer one, then beta
    and eta reduced. *)

val tidy : Kernel.term -> Kernel.thm -> Kernel.term * Kernel.thm
(** A universal predicate or membership with the truth values a fixed field
    contributes simplified away, as [⊤ ∧ P x] to [P x], and its law
    [⊢ ∀a value. operation a value = …] restated for the result. *)

val internal_constant : Kernel.term -> string option
(** A constant of a construction's internal namespace that a term mentions,
    if any: a form that does is not public. *)

val from_interface : ?public_membership:(Kernel.term * Kernel.thm * Kernel.term * Kernel.thm) ->
  ?exact:(Kernel.term * Kernel.thm, string) result Deferred.t -> Kernel.signature ->
  datatype:Datatype.t -> container:Container.t -> mapping:Container_map.t ->
  lifting:Kernel.term -> preserves:Kernel.thm -> map_equations:Kernel.thm list ->
  related_equations:Kernel.thm list -> t
(** Assemble an existing public datatype interface only after rechecking its
    map computation and exact public-relation preservation law. Constructor
    equations are closed checked simplification hints in the same signature;
    mathematical authority remains with the exact map and preservation laws.
    Guarded constructor metadata comes exclusively from the supplied matching
    datatype. Existing operation names grant no mathematical authority: a
    preservation law that does not state, up to beta-eta conversion, that
    the lift implies the container's relation fails with a message naming
    the lift.
    [public_membership] is a public membership [member] with its law
    [⊢ ∀y value. member y value = Container.member c y value] and a public
    universal predicate [every] with
    [⊢ ∀P value. every P value = (∀y. member y value ⇒ P y)]; both laws are
    rechecked, and without them the layer states membership semantically.
    [exact] is the exact relation lift with its law, or why there is none,
    as the field [relation] describes; the law is rechecked when it is first
    used. Without it the layer's lift is that of a datatype without a
    registered interface, and is not exact. *)

val register_interface : ?equal_by:Container_interface_registry.operation -> ?compare_by:Container_interface_registry.operation ->
  ?total:Container_interface_registry.operation -> Environment.t -> datatype:Datatype.t -> parameter:Kernel.simple_type ->
  t -> related_equations:Kernel.thm list -> member_equations:Kernel.thm list ->
  every_equations:Kernel.thm list -> related_monotone:Kernel.thm -> unit
(** Recheck the public interface, including its public membership and
    universal predicate, before publishing its immutable equation hints.
    Consumers must reconstruct compatibility at their actual instance. The
    hints include the monotonicity of the universal predicate, proved here
    from its agreement with membership, and of the relation lift,
    [related_monotone], which the caller proves; the inductive package reads
    them to accept premises that apply either operation. The optional
    operations are recorded as given. *)

module Make (_ : Datatype.Package) (_ : Unit_representation.S) (_ : Tuple.S) : sig
  val polynomial : Environment.t -> name:Ident.t -> related_name:Ident.t -> parameter:Kernel.simple_type ->
    Datatype.t -> fields:t list list -> t
  (** Assemble a finite datatype whose fields have independently certified
      functors of the same live parameter. Reconstruct all representation,
      constructor-map and public-relation laws before publishing the layer.
      Component interfaces remain available for guarded map/constructor calls;
      the outer constructor metadata comes from the actual source datatype.
      Failure rolls back all support and public declarations. *)

  val recursive_polynomial : Environment.t -> name:Ident.t -> related_name:Ident.t -> parameter:Kernel.simple_type ->
    Datatype.t -> fields:t option list list -> t
  (** Assemble a recursive datatype from independently certified ordinary fields
      and recursive holes. Reconstruct exact representation, independent-target
      constructor-map and public-relation preservation certificates before
      exposing the layer. [None] marks exactly a source recursive argument;
      invalid fields or late publication failures roll back all declarations. *)

  val recursive : Environment.t -> name:Ident.t -> related_name:Ident.t -> parameter:Kernel.simple_type ->
    ?fields:t option list list -> Datatype.t -> t
  (** Derive a recursive datatype's checked container, constructor map laws
      and explicitly named public structural relation. Internal support
      declarations remain separate from the relation's public namespace.
      [fields] gives, for each constructor and argument, the certified layer
      of a field holding the live parameter inside another type, whose
      positions end the container's paths; every such field needs one.
      Failure rolls back the whole construction. *)

  val registered : Environment.t -> name:Ident.t -> parameter:Kernel.simple_type -> Kernel.simple_type -> t option
  (** Reconstruct the registered public interface at the requested datatype
      instance. A comprehension's interface is recertified through its host
      type's layer and {!Container_comprehension}, its stored equations
      checked against the host's public operations there. Auxiliary type variables are freshened before source-parameter
      substitution, and both operation compatibility proofs are checked anew.
      The layer rebuilt, or built when the interface was registered
      ({!register}), is kept with the environment, and answers a request
      at the same type with the same live parameter, or with others that
      only rename the type variables, as the layer with its variables
      renamed: a datatype stored in a registered datatype is not
      certified again.
      A missing entry changes nothing; a failed reconstruction rolls back. *)

  val register : Environment.t -> name:Ident.t -> Container_interface_spec.t -> facts:Kernel.thm list -> unit
  (** Infer and validate one independent live argument from the public map,
      specialise a possibly heterogeneous relation lift, reconstruct the
      compatibility of the map and relation lift with the derived ones and of
      the membership and universal predicate with the stored values, and
      publish hints only after full certification. [facts] are the
      operations' constructor equations and the facts they are stated
      through. Each operation is registered with the facts that mention it,
      together with those that mention none of the four operations but
      define a constant its facts are stated through, as the datatype's
      eliminator is in a relation lift's equations, and so on for those:
      a fact stating one operation is never recorded as another's. An optional operation the
      specification adopts is recorded with the facts that mention it
      ({!Container_interface_registry.operation}). Wrong operation types, duplicate
      interfaces and failed proofs roll back.

      A specification with an invariance proof registers a comprehension of
      a certified host type instead: each operation is proved from [facts]
      to be the host's public operation at the representation, as
      [⊢ ∀f value. rep (map f value) = host_map f (rep value)], the
      invariance is checked to state [⊢ ∀f v. P (host_map f v) = P v], and
      the comprehension is certified as a container. Only the universal
      predicate's monotonicity is recorded for it. *)

  val create : Environment.t -> name:Ident.t -> ?interface_name:Ident.t -> parameter:Kernel.simple_type ->
    Kernel.simple_type -> t
  (** The layer of a type built from the live [parameter]: the identity at
      the parameter itself, a constant layer at a type without it, and
      otherwise function spaces with fixed domains, products and finite
      certified datatype layers, which share this checked interface. Products
      and fixed-domain function spaces compose these certified factors.
      Registered recursive datatype interfaces are reconstructed and reused
      before deriving a fresh layer. Unregistered recursive datatypes receive
      an explicitly public structural relation under [interface_name], which
      defaults to [name]; support declarations use independent internal names.
      A nested datatype, storing itself in containers with public relation
      lifts, receives the same structural layer when its other fields hold
      the parameter directly or not at all. A finite datatype may combine independently certified field functors,
      including nested live occurrences within constructor fields. Recursive
      outer datatypes retain one shared live argument, which may itself be
      a certified layer, such as an optional finite branching layer. *)

  val product : Environment.t -> name:Ident.t -> t -> t -> t
  (** Preserve both factor observations in a checked product layer. *)

  val function_ : Environment.t -> name:Ident.t -> domain:Kernel.simple_type -> t -> t
  (** Lift a layer over a fixed, possibly empty, observation domain. *)

  val compose : Environment.t -> name:Ident.t -> t -> t -> t
  (** Substitute an inner certified layer into an outer one. Maps compose
      componentwise and public relation lifts retain both layer interfaces;
      outer map auxiliaries remain separate from the inner live parameter. *)

  val combine : Environment.t -> name:Ident.t -> t list -> aggregate
  (** Combine a nonempty observation list using the tuple convention of
      the corecursor, retaining checked map and relation decompositions. *)
end
