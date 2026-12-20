(** Constructor views of codata whose single observation is a layer
    datatype, as [codata lazy_list α = Done | More α (lazy_list α)] declares.

    The codata type [T] is observed by one function [T.view] into a layer
    datatype [T.layer], whose constructors mirror the view's: one for each
    alternative, with the codata itself in a field replaced by the layer's
    last parameter. The view constructors are corecursive functions into [T],
    defined by [T.view (C x₁ … xₙ) = T.layer.C x₁ … xₙ], and the record
    keeps what pattern matching on them needs: that they exhaust [T], are
    distinct and injective, and a case analysis over them,
    [T.case f₁ … fₖ s = T.layer.case f₁ … fₖ (T.view s)]. All of it is
    derived, so a view adds no kernel rule and no axiom.

    The registry is immutable metadata kept beside the codata registry and
    joined across imports like it. *)

type t = private {
  codata : Ident.t;  (** The codata type the view belongs to. *)
  ty : Kernel.simple_type;  (** The codata type applied to its parameters. *)
  observation : Kernel.term;  (** [T.view], the single observation. *)
  layer : Ident.t;  (** The layer datatype the observation returns. *)
  constructors : Kernel.term list;
      (** The view constructors in declared order, at the parameters of [ty]. *)
  arities : int list;  (** The number of fields of each constructor, in the same order. *)
  case : Kernel.term;  (** The case analysis, taking a function for each constructor and then the value. *)
  view_constructors : Kernel.thm list;
      (** [⊢ ∀x₁ … xₙ. T.view (C x₁ … xₙ) = T.layer.C x₁ … xₙ], for each constructor. *)
  exhaust : Kernel.thm;
      (** [⊢ ∀s. ∨_C ∃x₁ … xₙ. s = C x₁ … xₙ], the shape of a datatype's
          [cases], so that a split over the view reads like one over a
          datatype. *)
  distinct : Kernel.thm list;  (** [⊢ ∀…. C xs ≠ D ys] for each pair of distinct constructors, the first earlier. *)
  injective : Kernel.thm list;
      (** [⊢ ∀…. C xs = C ys ⇔ x₁ = y₁ ∧ … ∧ xₙ = yₙ] for each constructor with fields. *)
  case_simps : Kernel.thm list;  (** [⊢ ∀…. T.case f₁ … fₖ (C xs) = fᵢ xs], for each constructor. *)
  case_view : Kernel.thm;
      (** [⊢ ∀f₁ … fₖ s. T.case f₁ … fₖ s = T.layer.case f₁ … fₖ (T.view s)]:
          the case analysis is the layer's, of the view. *)
  extensional : Kernel.thm;  (** [⊢ ∀s t. T.view s = T.view t ⇒ s = t]. *)
}

val make :
  codata:Ident.t -> ty:Kernel.simple_type -> observation:Kernel.term -> layer:Ident.t ->
  constructors:Kernel.term list -> case:Kernel.term -> view_constructors:Kernel.thm list -> exhaust:Kernel.thm ->
  distinct:Kernel.thm list -> injective:Kernel.thm list -> case_simps:Kernel.thm list -> case_view:Kernel.thm ->
  extensional:Kernel.thm -> t
(** Check and assemble a view. Every theorem must be closed and free of
    hypotheses, every constructor a constant whose result type is [ty], and
    [exhaust] must state the disjunction over the constructors in order; a
    view that does not fails. *)

val constructor_names : t -> string list
(** The canonical names of the view constructors, in declared order. *)

type state

val empty : state

val entries : state -> (Ident.t * t) list

val register : state -> t -> state
(** Add the view of a codata type. A codata type has at most one view, and
    a constructor name belongs to at most one. *)

val find : state -> Ident.t -> t option
(** The view of the named codata type. *)

val of_constructor : state -> Ident.t -> t option
(** The view one of whose constructors has the given canonical name. *)

val merge : state list -> state
(** Join the views of several imports, coalescing identical entries and
    refusing different views of one codata type. *)
