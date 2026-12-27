(** Structural shapes for recursive datatype container certificates. *)
type erasure = private {
  source : Datatype.t;
  target : Datatype.t;
  parameter : Kernel.simple_type;
  constant : Kernel.term;
  equations : Kernel.thm;
}

type positions = private {
  slot_type : Datatype.t;
  paths : Datatype.t;
  slots : Kernel.term option list list;
  here : Kernel.term;
  descend : Kernel.term;
  into : Kernel.term option list list;
      (** For each nested argument, in constructor and argument order, the
          path constructor [P → path → path] from a position of its
          container, of type [P], followed by a path in the value stored
          there; [None] at every other argument. *)
  within : Kernel.term option list list;
      (** For each field holding the live parameter inside another type, in
          constructor and argument order, the path constructor [P → path]
          from a position of its container, of type [P], at which the path
          ends; [None] at every other argument. *)
}

(** A field holding the live parameter inside another type, as [list α]
    does: its certified container at the live parameter, with the field's
    map, its public relation lift [lifting], of type [(α → α → prop) → F α
    → F α → prop], the law [preserves], [⊢ ∀R left right. lifting R left
    right ⇒ Container.related c R left right], and its exact relation lift
    at a [target] element type, with its law [⊢ ∀R left right. relation R
    left right = Container.related c R left right], or why it has none. *)
type field = {
  container : Container.t;
  mapping : Container_map.t;
  lifting : Kernel.term;
  preserves : Kernel.thm;
  relation : target:Kernel.simple_type -> (Kernel.term * Kernel.thm,string) result;
}

type contained

type prepared = private {
  erasure : erasure;
  positions : positions;
  presentation : Container.presentation;
  obligations : Container.prepared;
  equations : Kernel.thm list;
  contained : contained option list list;
      (** For each argument, the field it holds the live parameter in, with
          its laws, if any. *)
}

type relator = private { constant : Kernel.term; equations : Kernel.thm list }

val nested_readings : prepared -> Kernel.thm list
(** For each nested argument, in constructor and argument order, how the
    content graphs it stores read back to its stored values: [⊢ ∀u i rest
    element. (∃graph. contents (map contents u) i graph ∧ graph rest
    element) = (∃t. contents u i t ∧ contents t rest element)], with the
    nested argument's container and public map, beta-normal. *)

val admissibility : prepared -> Kernel.thm
(** Structural induction proves that every enabled finite path has exactly
    one stored live value and every other path has none. Fixed fields and
    live element types require no additional inhabitance assumptions. *)

val separating : prepared -> Kernel.thm
(** Equal recursive shapes and equal stored-value graphs determine equal
    datatype values, by structural induction on their recursive components. *)

val nested_realisations : prepared -> Kernel.thm list
(** For each nested argument, in constructor and argument order: a nested
    argument [s] of a shape is the erasure of a nested argument of the
    datatype whose paths through each container position [i] store what a
    supplied [graph i] does, when [graph i] is admissible at the shape
    stored at [i] and every shape stored in [s] realises its admissible
    graphs. The argument is the container's unique realisation of the
    values realising each [graph i], identified by {!separating}; no value
    is chosen. *)

val child_admissibility : prepared -> Kernel.thm list list
(** An admissible graph at a shape constructor restricts to an admissible
    graph at each recursive child, by prefixing paths with its slot. Results
    follow constructor order, then recursive-field order; nested arguments
    have none, their graphs being read through their containers' positions
    instead. No values are chosen. *)

val realisation_from_inclusion : prepared -> Kernel.thm
(** A value with the supplied shape realises an admissible graph as soon as
    every stored value belongs to that graph. Equality follows constructively
    from the two graph domains and functionality, without selecting defaults. *)

val mapping_equations : prepared -> container:Container.t -> mapping:Container_map.t -> Kernel.thm list
(** Constructor equations for a certified recursive datatype's derived map.
    Live fields are mapped, fixed fields retained, and every recursive child
    mapped by the same checked operation at an independent target type; a
    field holding the live parameter inside another type is mapped by its
    own map. *)

val relation_equivalence : prepared -> constant:Kernel.term -> equations:Kernel.thm list -> Kernel.thm
(** [⊢ ∀R left right. constant R left right = Container.related c R left
    right] for an existing structural relation lift [constant], of type
    [(α → β → prop) → T α → T β → prop] with [α] the live parameter and
    [β] any element type: by structural induction on [left] and case
    analysis of [right], computing both sides with the lift's checked
    [equations] and the container's content equations. A field holding the
    live parameter inside another type must have an exact relation lift of
    its own, which reads it. The lift is exact,
    not merely preserved, so it may serve as the container's public
    relation lift. A [constant] of another type, or a lift that is not
    shown exact, raises {!Refusal.Refused}. *)

val relation_preserves : prepared -> relator -> Kernel.thm
(** The public structural lift preserves shapes and relates every pair of
    values stored at a matching enabled path, by source structural induction.
    A nested argument's children, related by its container's public relation
    lift, are related containers by the induction hypothesis: so the lift
    relates the arguments' erasures by equality, and the values stored along
    a path through a common position. A field holding the live parameter
    inside another type, related by its own relation lift, has the related
    field's erasure and related values at each common position. *)

module Make (_ : Datatype.Package) (_ : Unit_representation.S) : sig
  val erase : Environment.t -> name:Ident.t -> parameter:Kernel.simple_type -> ?fields:field option list list ->
    Datatype.t -> erasure
  (** Replace direct live fields by the checked singleton, preserving fixed
      fields and recursively erasing immediate recursive components and,
      through their containers' maps, nested ones, whose containers must
      not themselves hold the live parameter. A field holding the live
      parameter inside another type is erased by its map of the constant
      function onto the singleton; [fields] gives, for each constructor and
      argument, its {!field}, and is required at each such field. The
      equations follow from the datatype's structural recursion theorem;
      this shape map alone is not a container certificate. *)

  val positions : Environment.t -> name:Ident.t -> ?fields:field option list list -> erasure -> positions
  (** Give every live field and recursive component a distinct slot, then
      form finite paths through recursive slots, and through the positions
      of nested arguments' containers, to live ones, or to a position of a
      field's container, as [fields] gives them ({!erase}). Fixed fields
      have no slot; both generated position types are parameter-independent.
      Whether a path is enabled remains a separate structural predicate. *)

  val prepare : Environment.t -> name:Ident.t -> parameter:Kernel.simple_type -> ?fields:field option list list ->
    Datatype.t -> prepared
  (** Define structural content graphs and the matching enabled-path predicate.
      A live field ends a path; a recursive component prepends its checked slot;
      a nested argument prepends a position of its container at which a value
      stored there holds the rest of the path, reading the folded children's
      graphs through the container's contents; a field holding the live
      parameter inside another type, as [fields] gives it ({!erase}), ends a
      path at a position of its container, which its erasure enables.
      The returned exact container obligations still require proofs of
      admissibility and unique graph realisation before certification. *)

  val constructor_realisation : prepared -> Kernel.thm list
  (** Reassemble each source constructor from its fixed fields, graph members
      at live slots, and realised recursive children. The resulting value has
      exactly the supplied constructor shape and admissible content graph. *)

  val constructor_existence : prepared -> Kernel.thm list
  (** Every admissible constructor graph has a realising value when its
      restricted recursive graphs do. Live-field witnesses come from their
      enabled graph domains; fixed fields are retained without defaults. *)

  val existence : prepared -> Kernel.thm
  (** Structural induction on the supplied finite shape constructs a value
      realising every admissible graph, including empty live or fixed types. *)

  val certify : Kernel.signature -> prepared -> Container.t
  (** Certify both exact obligations using structural admissibility, shape
      induction for existence, and graph separation for uniqueness. The
      separation is proved once: a nested datatype's existence proof uses
      it too, and takes it as given. *)

  val relator : Environment.t -> name:Ident.t -> prepared -> relator
  (** Define a constructor-wise structural relation at an explicit interface
      name. Fixed fields must agree; live fields satisfy the supplied relation
      and recursive children satisfy the same structural lift, as do the
      children stored in a nested argument, through its container's public
      relation lift, which it must have, or the relator is refused with
      {!Refusal.Refused}. Its checked equations mention public constructors
      and operations rather than shapes or paths. *)
end
