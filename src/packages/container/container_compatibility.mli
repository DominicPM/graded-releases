(** Agreement of a datatype's existing public operations with those its
    certified container derives, by structural induction on the datatype.

    Each proof computes both operations on every constructor with their
    checked constructor equations, the induction hypotheses rewriting the
    recursive children. [rules] are further checked equations the
    computation may use, such as the map equations of the layers of the
    datatype's fields and the rules that unfold their public forms. The
    names of the operations grant nothing. *)

val mapping : Datatype.t -> derived:Container_map.t -> rules:Kernel.thm list -> constant:Kernel.term ->
  equations:Kernel.thm list -> Kernel.thm
(** [⊢ ∀f value. derived f value = constant f value] for an existing map
    [constant] of the derived map's type, whose constructor equations are
    [equations]; [rules] include the derived map's own. *)

val relator : Datatype.t -> derived:Kernel.term -> rules:Kernel.thm list -> constant:Kernel.term ->
  equations:Kernel.thm list -> Kernel.thm
(** [⊢ ∀R left right. derived R left right = constant R left right] for an
    existing relation lift of the derived lift's type, by structural
    induction on [left] and case analysis of [right]; [rules] include the
    derived lift's equations. *)

val relation : Datatype.t -> Container.presentation -> constant:Kernel.term -> equations:Kernel.thm list ->
  same:Kernel.thm list -> different:Kernel.thm list -> fields:Kernel.thm list -> Kernel.thm
(** [⊢ ∀R left right. constant R left right = Container.related c R left
    right] for an existing relation lift of type [(α → β → prop) → T α →
    T β → prop], with [α] the live parameter and [β] any element type: the
    lift is exact. By structural induction on [left] and case analysis of
    [right]: [same] and [different], as
    {!Container_constructor.relation_equations} states them at [β], reduce
    the container's relation on constructors to its components'; [fields]
    are the exact laws [⊢ ∀R left right. relation R left right =
    Container.related f R left right] of the fields' layers, read
    backwards; and the lift's [equations] compute the other side. *)

val relator_monotone : ?fields:Kernel.thm list -> Datatype.t -> derived:Kernel.term -> rules:Kernel.thm list ->
  constant:Kernel.term -> compatible:Kernel.thm -> Kernel.thm
(** [⊢ ∀R S left right. (∀x y. R x y ⇒ S x y) ⇒ constant R left right ⇒
    constant S left right], given the agreement [compatible] of [constant]
    with the derived lift as {!relator} proves it: the derived lift is
    monotone by structural induction, with [rules] computing it. [fields]
    are the same laws of the lifts of the layers of the datatype's fields,
    by which the derived lift relates a field holding the parameter inside
    another type; none by default. *)

val member : Datatype.t -> Container.presentation -> rules:Kernel.thm list -> fields:Kernel.thm list ->
  constant:Kernel.term -> equations:Kernel.thm list -> Kernel.thm
(** [⊢ ∀y value. constant y value = Container.member c y value] for an
    existing membership [α → T α → prop]; [rules] compute the container's
    contents on constructors. [fields] are the membership laws
    [⊢ ∀y value. member y value = Container.member f y value] of the
    layers of the datatype's fields, whose contents a constructor's
    contents comprise, if any. *)

val every : ?fields:Kernel.thm list -> Datatype.t -> Container.presentation -> every:Kernel.term -> member:Kernel.term ->
  every_equations:Kernel.thm list -> member_equations:Kernel.thm list -> Kernel.thm
(** [⊢ ∀P value. every P value = (∀y. member y value ⇒ P y)] for an
    existing universal predicate [(α → prop) → T α → prop], from the two
    operations' constructor equations. [fields] are the same laws of the
    layers of the datatype's fields,
    [⊢ ∀P value. every_f P value = (∀y. member_f y value ⇒ P y)], through
    which the equations state a field holding the parameter inside another
    type, as [all P l] for a list [l]; none by default. *)
