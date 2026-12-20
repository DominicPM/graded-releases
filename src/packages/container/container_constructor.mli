(** Conditional constructor reassembly shared by finite and recursive
    container presentations. This API derives theorems, never metadata authority. *)
val realisation : Container.presentation -> source:Datatype.t -> shapes:Datatype.t ->
  components:Container.presentation list list -> branches:Kernel.term list list ->
  shape_equations:Kernel.thm list -> equations:Kernel.thm list -> admissibility:Kernel.thm -> Kernel.thm list
(** Components and their typed path injections follow actual constructor
    argument order, with corresponding constructors in [source] and [shapes].
    Supplied component values must already have the specified shape and content
    graph restrictions. Checked computation laws and aggregate admissibility
    then give the exact source-constructor shape and whole graph. No component
    representation or recursive inhabitant is assumed or selected. *)

val existence : Container.presentation -> realisations:Kernel.thm list -> components:Container.t option list list ->
  restrictions:Kernel.thm list list -> Kernel.thm list
(** Eliminate finitely many component witnesses from conditional reassembly.
    [Some certificate] supplies a field witness through its representation and
    exact restricted admissibility; [None] retains that component's existential
    realisation as an explicit premise, suitable for recursive induction.
    Witnesses are chosen only locally by existential elimination, never choice. *)

val inductive_existence : Container.presentation -> shapes:Datatype.t -> constructors:Kernel.thm list ->
  children:Kernel.thm list list -> Kernel.thm
(** Structural induction on supplied shapes realises all admissible graphs.
    [constructors] give conditional constructor existence; [children] give the
    corresponding recursive graph restrictions in premise order. Every child
    witness comes from the matching induction hypothesis at its restricted
    graph. The derived theorem asserts existence only, without selecting a map. *)

val contents : Container.presentation -> source:Datatype.t -> components:Container.presentation list list ->
  branches:Kernel.term list list -> equations:Kernel.thm list -> position_rules:Kernel.thm list -> Kernel.thm list list
(** Restrict a source constructor's complete graph along each typed component
    injection. Checked computation and position laws identify exactly the
    corresponding field or recursive-child graph, with no chosen elements. *)

val mapping_equations : Kernel.signature -> container:Container.t -> mapping:Container_map.t ->
  source:Datatype.t -> shapes:Datatype.t -> components:Container.t list list -> fields:Container_map.t list list ->
  branches:Kernel.term list list -> shape_equations:Kernel.thm list -> realisations:Kernel.thm list ->
  projections:Kernel.thm list list -> Kernel.thm list
(** Derive constructor map equations from exact certified aggregate/component
    maps, checked constructor realisation and typed graph projections. Every
    component map uses the aggregate's independent target type. Actual container
    presentations and map laws are revalidated in the supplied signature. *)

val related : ?target:Kernel.simple_type -> Container.presentation -> source:Datatype.t -> shapes:Datatype.t -> positions:Datatype.t ->
  components:Container.presentation list list -> branches:Kernel.term list list -> equations:Kernel.thm list ->
  shape_equations:Kernel.thm list -> Kernel.thm list
(** Corresponding component semantic relations imply the aggregate semantic
    relation on each matching source constructor. Distinct typed positions
    select the exact component, including recursive prefix components.
    The relation runs from the live parameter to [target], by default the
    parameter itself, and the right values are read at [target]. *)

val reflects : ?target:Kernel.simple_type -> Container.presentation -> source:Datatype.t -> shapes:Datatype.t ->
  components:Container.presentation list list -> branches:Kernel.term list list -> contents:Kernel.thm list list ->
  shape_equations:Kernel.thm list -> Kernel.thm list
(** The converse of {!related}, for a relation from the live parameter to
    [target], by default the parameter itself: values of one source
    constructor related by the aggregate have their corresponding fields
    and recursive children related by the components,
    [⊢ ∀R lefts rights. related c R (C lefts) (C rights) ⇒
    related f_1 R left_1 right_1 ∧ … ∧ related f_n R left_n right_n].
    Injectivity of the shape constructor equates the fields' shapes, and
    [contents], the restrictions {!contents} proves, read each field's
    stored values back at its typed injection. A constructor without
    fields gives [⊤]. *)

val relation_equations : ?target:Kernel.simple_type -> Container.presentation -> source:Datatype.t -> shapes:Datatype.t ->
  related:Kernel.thm list -> reflects:Kernel.thm list -> shape_equations:Kernel.thm list -> Kernel.thm list * Kernel.thm list
(** The aggregate relation on constructors, from {!related} and {!reflects}
    at the same [target]: for each source constructor,
    [⊢ ∀R lefts rights. related c R (C lefts) (C rights) =
    (related f_1 R left_1 right_1 ∧ … ∧ related f_n R left_n right_n)],
    and for each ordered pair of different constructors
    [⊢ ∀R lefts rights. related c R (C lefts) (D rights) = ⊥], as their
    shape constructors differ. *)

val relation_case : Container.presentation -> relation:Kernel.term -> left:Kernel.term -> right:Kernel.term ->
  equation:Kernel.thm -> semantic:(Kernel.term list -> Kernel.thm) -> fields:(Kernel.term -> Kernel.thm) list -> Kernel.thm
(** Reconstruct one public constructor-relation implication. The computation
    equation gives matching right-constructor witnesses. Each field callback
    proves its public-to-semantic implication at that witness; [semantic]
    combines those exact semantic relations. Existential elimination and
    checked equality transport return the aggregate implication. *)
