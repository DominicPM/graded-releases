(** A checked, constructive container presentation of a type expression.
    Neither positivity nor representability is accepted on a Boolean flag. *)

(** {1 Certified presentations}

    Declared and documented in {!Container_certificate}. *)

type presentation = Container_certificate.presentation = {
  parameter : Kernel.simple_type;
  value_type : Kernel.simple_type;
  shape_type : Kernel.simple_type;
  position_type : Kernel.simple_type;
  shape : Kernel.term;
  contents : Kernel.term;
  enabled : Kernel.term;
}
type prepared = Container_certificate.prepared
type t = Container_certificate.t = private {
  presentation : presentation;
  admissibility : Kernel.thm;
  representation : Kernel.thm;
}
val prepare : Kernel.signature -> presentation -> prepared
val obligations : prepared -> Kernel.term * Kernel.term
val certify : Kernel.signature -> prepared -> Kernel.thm -> Kernel.thm -> t
val admissible : presentation -> Kernel.term -> Kernel.term -> Kernel.term
val related : presentation -> Kernel.term -> Kernel.term -> Kernel.term -> Kernel.term
val related_between : presentation -> presentation -> Kernel.term -> Kernel.term -> Kernel.term -> Kernel.term
val member : presentation -> Kernel.term -> Kernel.term -> Kernel.term
val every : presentation -> Kernel.term -> Kernel.term -> Kernel.term
val instantiate : (Kernel.simple_type * Kernel.type_variable) list -> t -> t
val generic : presentation
val generic_target : presentation
val generic_final : presentation
val generic_certificate : t
val generic_target_certificate : t

(** {1 Laws of certified containers} *)

val realisation_from_inclusion : presentation -> Kernel.thm -> Kernel.thm
(** Given the checked admissibility law for stored-value graphs, any candidate
    of the supplied shape realises an admissible graph when all its contents
    belong to that graph. This uses domain equality and functionality only;
    neither recursive datatypes nor inhabited element types are required. *)

val representation_from_existence : presentation -> existence:Kernel.thm -> separating:Kernel.thm -> Kernel.thm
(** Combine realisation of admissible graphs with separation by shape and
    contents to obtain the exact unique-realisation certificate. The result
    retains the hypotheses and joins the grades of the supplied proofs. *)

val related_mono : presentation -> Kernel.thm
(** Pointwise strengthening of the element relation strengthens its lifted
    container relation, without changing either shape or enabled positions. *)

val separating : t -> Kernel.thm
(** Equal shapes and content graphs determine equal values. *)

val map_unique : t -> Kernel.term -> Kernel.term -> Kernel.thm
(** [map_unique container f value] proves unique existence of the value with
    the same shape and contents transported by [f], without arbitrary choice. *)

val identity : Kernel.signature -> unit:Kernel.term -> unit_unique:Kernel.thm ->
  parameter:Kernel.simple_type -> t
(** The identity container, derived from the supplied singleton's checked law. *)

val identity_related : unit:Kernel.term -> ?target:Kernel.simple_type -> t -> Kernel.thm
(** [⊢ ∀R left right. related R left right = R left right]: its lifted
    relation is the original relation on values. The relation's second
    argument, and [right], have type [target], by default the live
    parameter. *)

val identity_member : unit:Kernel.term -> t -> Kernel.thm
(** [⊢ ∀y value. member y value = (y = value)]: the identity container
    stores exactly its value, at the position [unit]. *)

val constant : Kernel.signature -> position_type:Kernel.simple_type ->
  parameter:Kernel.simple_type -> Kernel.simple_type -> t
(** A fixed field, with no enabled recursive positions. The fixed type may
    itself be empty; certification does not claim inhabitance. *)

val constant_related : ?target:Kernel.simple_type -> t -> Kernel.thm
(** [⊢ ∀R left right. related R left right = (left = right)]: its lifted
    relation is equality of the fixed values, for a relation to [target],
    by default the live parameter. *)

val constant_member : t -> Kernel.thm
(** [⊢ ∀y value. member y value = ⊥]: a fixed field stores nothing. *)

val relate_unique : t -> Kernel.thm
(** [⊢ ∀G value. (∀position x. contents value position x ⇒ ∃!y. G x y) ⇒
    ∃!other. related G value other], for [G] from the live parameter to a
    fresh element type. A relation that is functional on the stored values
    lifts to a unique related value, built by unique realisation of the
    image graph; no choice is used. The statement applies the container's
    operations without beta-reducing them, as {!related} does. *)

val related_equality : t -> Kernel.thm
(** [⊢ ∀left right. related (λa b. a = b) left right = (left = right)]: the
    lifted equality is equality, by separation. *)

val every_member : t -> Kernel.thm
(** [⊢ ∀P value. every P value = (∀x. member x value ⇒ P x)]: the universal
    predicate holds of every member. *)

val related_converse : ?target:Kernel.simple_type -> t -> Kernel.thm
(** [⊢ ∀R left right. related (λy x. R x y) right left = related R left
    right], for [R] from the live parameter to a fresh element type: the
    lift of the converse is the converse of the lift. *)

val related_member : ?target:Kernel.simple_type -> t -> Kernel.thm
(** [⊢ ∀R left right x. related R left right ⇒ member x left ⇒
    ∃y. member y right ∧ R x y], for [R] to a fresh element type: a value
    stored in one of two related values is related to one stored in the
    other, at the same position. *)

val related_mono_member : ?target:Kernel.simple_type -> t -> Kernel.thm
(** [⊢ ∀R S left right. (∀x y. member x left ⇒ member y right ⇒ R x y ⇒
    S x y) ⇒ related R left right ⇒ related S left right], for [R] and [S]
    to a fresh element type: the lift depends on the relation only at the
    values the two values store. *)

val related_compose : ?target:Kernel.simple_type -> ?final:Kernel.simple_type -> t -> Kernel.thm
(** [⊢ ∀R S left middle right. related R left middle ⇒ related S middle
    right ⇒ related (λx z. ∃y. R x y ∧ S y z) left right], at the live
    parameter and two fresh element types: the lift of a composite relation
    relates what the lifts relate in turn. A position the first value
    stores at is one the middle value stores at, so no element is
    invented.

    Each of these four laws takes its fresh element types as [target] and
    [final] when they are given. *)

(** {1 Laws proved once}

    Generic laws are proved once over an opaque presentation, whose
    operations are variables, and instantiated at each certified container.
    Their proofs never unfold a container's own shape, contents or
    enabling. *)

val generic_law : Kernel.thm -> Kernel.thm
(** Close a law proved from the four generic certificates, and from no other
    hypothesis, into [⊢ ∀operations. certificates ⇒ law]. *)

val instantiate_law : t -> target:Kernel.simple_type -> Kernel.thm -> Kernel.thm
(** [instantiate_law c ~target law] instantiates a closed generic law at [c]
    and at its instance with element type [target], discharging both
    certificates. The result joins the grades of the law and certificates. *)

val instantiate_generic : t -> target:Kernel.simple_type -> ?final:Kernel.simple_type -> Kernel.thm -> Kernel.thm
(** {!instantiate_law}, and, for a law over {!generic_final} too, which
    quantifies its shape and contents first, at the instance with element
    type [final]. *)

val fresh_element : ?avoid:Kernel.simple_type list -> ?name:string -> t -> Kernel.simple_type
(** A type variable, named [name] (by default [β]) or a primed variant,
    occurring neither in [avoid] nor in the container's types and
    operations: an independent element type for its laws. *)

val admissibility_rules : t -> Kernel.term -> Kernel.thm * Kernel.thm * Kernel.thm
(** The admissibility certificate at a value as three rules:
    [∀position. (∃x. contents value position x) ⇒ enabled (shape value) position],
    its converse, and [∀position x y. contents value position x ∧
    contents value position y ⇒ x = y]. *)

val admissible_by :
  ?opaque:Kernel.term list -> presentation -> Kernel.term -> Kernel.term -> domain:Kernel.thm list -> functional:Kernel.thm ->
  Kernel.thm
(** [admissible_by c shape graph ~domain ~functional] proves
    [admissible c shape graph], searching both inclusions between the graph's
    domain and the enabled positions from [domain], with the operations
    [opaque] searched as opaque relations ({!Container_proof.derive});
    [functional] proves [∀position x y. graph position x ∧ graph position y
    ⇒ x = y] up to beta conversion. *)
