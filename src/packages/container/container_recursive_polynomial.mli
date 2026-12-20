(** Structural shapes for recursive datatypes with independently certified
    nonrecursive fields. Definitions alone give no container certificate. *)
type shape = private {
  source : Datatype.t;
  parameter : Kernel.simple_type;
  datatype : Datatype.t;
  fields : Container.t option list list;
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
  fields : Kernel.term option list list;
}

val admissibility : prepared -> Kernel.thm
(** Source structural induction proves the exact graph-domain/functionality
    obligation. Terminal paths specialise the actual component certificate;
    recursive prefixes specialise the matching child induction hypothesis.
    No shape/position inhabitance assumptions or choice principle are added. *)

val separating : prepared -> Kernel.thm
(** Source induction recovers all ordinary fields from their checked separation
    laws and recursive children from their induction hypotheses. Corresponding
    graphs are recovered at exact typed path injections; no values are chosen. *)

val component_admissibility : prepared -> Kernel.thm list list
(** Restrict an admissible constructor-shaped graph along every typed path
    injection. Ordinary fields satisfy their own component admissibility;
    recursive children satisfy the same aggregate admissibility at their
    supplied child shapes. No graph element is selected. *)

val component_contents : prepared -> Kernel.thm list list
(** Restrict constructor contents at every typed field/child path injection,
    obtaining exactly that component's content graph. *)

val constructor_realisation : prepared -> Kernel.thm list
(** Reassemble each source constructor from explicitly realised ordinary fields
    and recursive children. The supplied root shape and admissible graph are
    recovered exactly, using the shared graph-inclusion realisation theorem.
    No field, recursive value or empty-type inhabitant is invented. *)

val constructor_existence : prepared -> Kernel.thm list
(** Admissible constructor graphs are realised whenever their recursive child
    graphs are realised. Checked component representations provide ordinary
    fields by finite existential elimination, including fixed empty fields. *)

val existence : prepared -> Kernel.thm
(** Shape structural induction provides a source value realising every
    admissible graph. Child admissibility restricts the supplied root graph;
    constructor existence combines their inductively supplied witnesses with
    certified ordinary fields, without any choice or inhabitance premise. *)

val certify : Kernel.signature -> prepared -> Container.t
(** Reconstruct admissibility, graph existence and separation, then certify
    both exact container obligations in the current signature. Structural
    definitions alone cannot establish this representation certificate. *)

val constructor_related : ?target:Kernel.simple_type -> prepared -> Kernel.thm list
(** Corresponding ordinary-field and recursive-child semantic relations imply
    the aggregate semantic relation on matching original constructors, for
    a relation from the live parameter to [target], by default the
    parameter. *)

val constructor_reflects : ?target:Kernel.simple_type -> prepared -> Kernel.thm list
(** The converse of {!constructor_related}, for a relation from the live
    parameter to [target], by default the parameter: the aggregate relation
    on matching original constructors gives each ordinary field's and each
    recursive child's semantic relation, read at its typed path injection. *)

val constructor_relation_equations : ?target:Kernel.simple_type -> prepared -> Kernel.thm list * Kernel.thm list
(** {!Container_constructor.relation_equations}: the aggregate relation on
    two values of one constructor is the conjunction of its components'
    relations, and on values of different constructors it is [⊥], for a
    relation from the live parameter to [target], by default the parameter. *)

val relation_preserves : Kernel.signature -> prepared -> relator -> fields:Kernel.thm option list list -> Kernel.thm
(** Source induction transports the public lift to the exact semantic relation.
    Ordinary fields require closed current-signature proofs of their supplied
    lifts; recursive children use only the corresponding induction hypotheses.
    Field entries are [None] exactly at recursive arguments. *)

val mapping_equations : Kernel.signature -> prepared -> container:Container.t -> mapping:Container_map.t ->
  fields:Container_map.t option list list -> Kernel.thm list
(** Ordinary fields use their supplied certified maps; recursive children use
    the aggregate map itself. Constructor equations retain an independent
    aggregate target type and all fixed field/index parameters. *)

module Make (_ : Datatype.Package) : sig
  val relator : Environment.t -> name:Ident.t -> prepared -> fields:Kernel.term option list list -> relator
  (** Define a public structural lift using supplied ordinary-field relations
      and the same lift at recursive children. Exact constructor equations
      mention original constructors and supplied field lifts, with no shape or
      content constants. Closed well-typed fields are required; preservation
      remains a separate proof obligation, and failure rolls back declarations. *)

  val shape : Environment.t -> name:Ident.t -> parameter:Kernel.simple_type ->
    Datatype.t -> fields:Container.t option list list -> shape
  (** Field entries follow original constructor arguments: [None] exactly at
      recursive children and [Some certificate] at every other field. Preserve
      recursive shape children and replace other fields by their certified
      shapes. Abstract every shape field before concrete instantiation, so
      fixed empty types remain present without invented inhabitants. The
      checked primitive fold supplies exact structural constructor equations.
      Invalid interfaces are rejected before any declaration. *)

  val positions : Environment.t -> name:Ident.t -> shape -> positions
  (** Finite typed paths have a terminal injection for each nonrecursive
      field's own position type, and a recursive prefix for each recursive
      child. The branch table follows original constructor argument order.
      An unused position requires no field/index inhabitant. Neither these
      constructors nor their distinctness laws establish graph admissibility. *)

  val prepare : Environment.t -> name:Ident.t -> positions -> prepared
  (** Define content graphs and enabled paths by structural folds. Ordinary
      fields use their own certified graphs at terminal indices; recursive
      children prepend their distinct typed path constructor. The exact
      container obligations remain unproved: structural metadata and these
      computation equations alone grant no representation authority. *)


end
