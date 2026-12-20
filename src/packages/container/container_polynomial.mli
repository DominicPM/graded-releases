(** Finite datatype polynomials assembled from independently certified fields.
    Their structural definitions are separate from container certification. *)
type shape = private {
  source : Datatype.t;
  parameter : Kernel.simple_type;
  datatype : Datatype.t;
  fields : Container.t list list;
  constant : Kernel.term;
  equations : Kernel.thm list;
}

type positions = private {
  shape : shape;
  datatype : Datatype.t;
  unused : Kernel.term;
  branches : Kernel.term list list;
}

type prepared = private {
  positions : positions;
  presentation : Container.presentation;
  obligations : Container.prepared;
  equations : Kernel.thm list;
}

type relator = private {
  constant : Kernel.term;
  equations : Kernel.thm list;
  fields : Kernel.term list list;
}

val admissibility : prepared -> Kernel.thm
(** Select the checked field certificate at each constructor and typed index.
    The graph has exactly one value at every enabled position and none
    elsewhere, without assuming that fixed fields or index types are inhabited. *)

val separating : prepared -> Kernel.thm
(** Equal constructor shapes and equal stored-value graphs determine equal
    values. Each field is recovered using its own checked separation law. *)

val field_admissibility : prepared -> Kernel.thm list list
(** An admissible graph at a constructor shape restricts to an admissible
    graph at each field, by its typed position injection. Results follow
    constructor order, then field order; no graph members are chosen. *)

val field_contents : prepared -> Kernel.thm list list
(** Reindexing a constructor's contents along a field's typed injection gives
    exactly that field's contents. The graph equalities need no inhabitants. *)

val constructor_realisation : prepared -> Kernel.thm list
(** Realised component graphs reassemble the corresponding source constructor
    with exactly the supplied shape and global admissible graph. Every fixed
    field is supplied explicitly; empty fields never receive default values. *)

val constructor_existence : prepared -> Kernel.thm list
(** Each admissible constructor-shaped graph has a realising source value.
    Component representation certificates provide finitely many existential
    witnesses, which are eliminated locally without any choice principle. *)

val existence : prepared -> Kernel.thm
(** Every admissible graph is realised, by cases on its constructor shape.
    Component types may be empty; only their checked representation laws
    provide the field values used in each case. *)

val certify : Kernel.signature -> prepared -> Container.t
(** Reconstruct and check both exact container obligations. Representation
    combines constructive existence with fieldwise separation; no declared
    shape or position metadata alone can establish this certificate. *)

val constructor_related : ?target:Kernel.simple_type -> prepared -> Kernel.thm list
(** Component semantic relations at corresponding fields imply the aggregate
    semantic relation on the matching original constructor. The proof selects
    each field's typed positions rather than searching expanded nested graphs.
    The relation runs from the live parameter to [target], by default the
    parameter. *)

val constructor_reflects : ?target:Kernel.simple_type -> prepared -> Kernel.thm list
(** The converse of {!constructor_related}, for a relation from the live
    parameter to [target], by default the parameter: the aggregate relation
    on matching original constructors gives each field's semantic relation,
    read at its typed position injection. *)

val constructor_relation_equations : ?target:Kernel.simple_type -> prepared -> Kernel.thm list * Kernel.thm list
(** {!Container_constructor.relation_equations}: the aggregate relation on
    two values of one constructor is the conjunction of its components'
    relations, and on values of different constructors it is [⊥], for a
    relation from the live parameter to [target], by default the parameter. *)

val relation_preserves : Kernel.signature -> prepared -> relator -> fields:Kernel.thm list list -> Kernel.thm
(** Prove preservation by the public relation from exact closed preservation
    theorems for its supplied field lifts. Wrong or foreign component proofs
    are rejected; relation definitions alone grant no preservation authority. *)

val mapping_equations : Kernel.signature -> prepared -> container:Container.t -> mapping:Container_map.t ->
  fields:Container_map.t list list -> Kernel.thm list
(** Mapping a source constructor maps every field with its own certified map,
    at the aggregate map's independent target type. All supplied root and
    component computation laws are rechecked against their exact containers. *)

module Make (_ : Datatype.Package) : sig
  val relator : Environment.t -> name:Ident.t -> prepared -> fields:Kernel.term list list -> relator
  (** Define a public constructor-wise relation using each supplied field lift.
      Only matching constructors are related. Definitions mention the original
      constructors and supplied lifts, with no shape or content representation.
      Field terms must be closed, well typed and in the current signature;
      preservation by those lifts remains a separate proof obligation. *)

  val shape : Environment.t -> name:Ident.t -> parameter:Kernel.simple_type ->
    Datatype.t -> fields:Container.t list list -> shape
  (** Preserve the source constructor and replace each field by its own
      certified shape. Fields may have different functors of the shared live
      parameter. The shape schema abstracts every field type before concrete
      instantiation, so fixed empty types require no invented inhabitants.
      Only finite, non-recursive source constructor signatures are accepted.
      This map and its checked equations alone are not a container certificate.
      Invalid field interfaces are rejected before any declaration. *)

  val positions : Environment.t -> name:Ident.t -> shape -> positions
  (** Tag each constructor field's own position type with a distinct typed
      injection. Constructor order and field order agree with [shape.fields].
      An unused position keeps the index type inhabited even when all field
      position types are empty; no such position is claimed to be enabled. *)

  val prepare : Environment.t -> name:Ident.t -> positions -> prepared
  (** Define stored-value graphs and enabled positions by selecting a field's
      typed position injection and using its certified component interface.
      The returned exact admissibility and representation obligations are
      still unproved; this construction grants no representability authority. *)
end
