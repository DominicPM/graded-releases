(** Constructive maps derived from checked container certificates. *)
type t = private {
  target_parameter : Kernel.simple_type;
  constant : Kernel.term;
      (** The closed map operation at its public function type. An opaque
          phantom index may be retained through an applied canonical
          predicate argument; this term need not be a bare constant. *)
  computation : Kernel.thm;
}
val define : Environment.t -> name:Ident.t -> Container.t -> t

val instantiate : (Kernel.simple_type * Kernel.type_variable) list -> t -> t
(** The map at other types: the substitution applied to its target
    parameter, its operation and its computation law. *)

val certify : Kernel.signature -> Container.t -> target_parameter:Kernel.simple_type ->
  constant:Kernel.term -> computation:Kernel.thm -> t
(** Reuse an existing operation by checking its exact shape-and-transported-graph
    computation law. The supplied target type must remain independent of all
    source and fixed parameters; names carry no mathematical authority. A
    law that does not state that computation, up to beta-eta conversion,
    fails with a message naming the operation. *)

val identity_equation : Container.t -> t -> Kernel.thm
(** The canonical identity container maps a value by the supplied function. *)

val constant_equation : t -> Kernel.thm
(** A canonical constant container's map preserves its fixed value. *)

val function_equation : tuple:(module Tuple.S) -> Container.t -> t -> component:t -> Kernel.thm
(** A fixed-domain function container maps its component at every index. *)

val datatype_equations : Container_datatype.prepared -> t -> Kernel.thm list
(** Constructor equations for a finite datatype layer's derived map. *)

val product_equation : tuple:(module Tuple.S) -> Container_product.t -> t -> left:t -> right:t -> Kernel.thm
(** A product's derived map applies the corresponding derived map to each
    component, at independently instantiated source and target types. *)

val identity_law : Container.t -> t -> Kernel.thm
(** Mapping the identity preserves every value of a certified container. *)

val composition_law : Container.t -> t -> Kernel.thm
(** Successive maps equal a map of the composite, at independent source,
    intermediate and target types, preserving all fixed parameters. *)

(** {1 Generic laws}

    These laws hold for every certified map. Each is proved once, over an
    opaque certified presentation, and instantiated at the supplied container
    and map, so no container's contents are unfolded. Statements apply the
    container's operations without beta-reducing them, as {!Container.related}
    does; [contents] is the source presentation's at the source element type
    and the target's at the map's target type. All are grade [I] given
    constructive certificates: values come from unique realisation alone. *)

val contents_map : Container.t -> t -> Kernel.thm
(** [⊢ ∀f value position y. contents (map f value) position y =
    (∃x. contents value position x ∧ y = f x)]. *)

val congruence : Container.t -> t -> Kernel.thm
(** [⊢ ∀f g value. (∀position x. contents value position x ⇒ f x = g x) ⇒
    map f value = map g value]: a map depends only on the stored values. *)

val member_congruence : Container.t -> t -> Kernel.thm
(** [⊢ ∀f g value. (∀x. member x value ⇒ f x = g x) ⇒ map f value = map g
    value], {!congruence} stated through {!Container.member}. *)

val member_map : Container.t -> t -> Kernel.thm
(** [⊢ ∀f y value. member y (map f value) = (∃x. member x value ∧ y = f x)],
    with {!Container.member} at the target on the left. *)

val injective : Container.t -> t -> Kernel.thm
(** [⊢ ∀g left right. (∀a b. g a = g b ⇒ a = b) ⇒ map g left = map g right ⇒
    left = right]: mapping an injective function is injective. *)

val injective_on : Container.t -> t -> Kernel.thm
(** [⊢ ∀P g left right. (∀a b. P a ⇒ P b ⇒ g a = g b ⇒ a = b) ⇒
    (∀position x. contents left position x ⇒ P x) ⇒
    (∀position x. contents right position x ⇒ P x) ⇒
    map g left = map g right ⇒ left = right]: a function need only be
    injective on what the two values store. {!injective} is its instance at
    the predicate that holds everywhere. *)

val lift_on : Container.t -> t -> Kernel.thm
(** [⊢ ∀P g value. (∀a b. P a ⇒ P b ⇒ g a = g b ⇒ a = b) ⇒
    (∀position y. contents value position y ⇒ ∃x. P x ∧ g x = y) ⇒
    ∃source. map g source = value ∧ (∀position x. contents source position x ⇒ P x)]:
    a value storing only images of values satisfying [P], on which [g] is
    injective, is the image of a value storing only such values. {!lift} is
    its instance at the predicate that holds everywhere. *)

val lift : Container.t -> t -> Kernel.thm
(** [⊢ ∀g value. (∀a b. g a = g b ⇒ a = b) ⇒
    (∀position y. contents value position y ⇒ ∃x. g x = y) ⇒
    ∃source. map g source = value]: a value whose stored values all lie in
    the image of an injective function is the image of a value. Positions
    without contents need no preimage, so no element is ever invented. *)

val related_map : Container.t -> t -> Kernel.thm
(** [⊢ ∀G f value. (∀position x. contents value position x ⇒ G x (f x)) ⇒
    related G value (map f value)], for [G] from the source element type to
    the map's target type. *)

val related_map_left : ?final:Kernel.simple_type -> Container.t -> t -> Kernel.thm
(** [⊢ ∀Q f value other. related Q (map f value) other = related (λx z.
    Q (f x) z) value other], for [Q] from the map's target type to a third
    element type [final], by default a fresh one: relating an image is
    relating through the map. *)

val related_map_right : ?final:Kernel.simple_type -> Container.t -> t -> Kernel.thm
(** [⊢ ∀Q f value other. related Q other (map f value) = related (λz x.
    Q z (f x)) other value], for [Q] from a third element type [final] to
    the map's target type: {!related_map_left} with the image on the
    right. *)
