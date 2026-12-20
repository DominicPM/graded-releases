(** The theorems of codata declared with constructors,
    [codata T α = C₁ … | C₂ …].

    The front end declares the parts first: the layer datatype [T.layer α σ],
    with a constructor for each of [T]'s and the codata in a field replaced
    by [σ]; the codata [T α] observed by [T.view : T α → T.layer α (T α)];
    each constructor as a corecursive function with
    [T.view (C x₁ … xₙ) = T.layer.C x₁ … xₙ]; and the case analysis
    [T.case f₁ … fₖ s = T.layer.case f₁ … fₖ (T.view s)]. This module proves,
    from those definitions, the layer's theorems and the codata's
    coinduction alone, everything pattern matching on the constructors
    needs, and assembles the view. Every theorem is proved within the join
    of the grades of the definitions and layer theorems it is proved from,
    [I] when they are. *)

open Kernel

val prove :
  codata:Ident.t -> ty:simple_type -> observation:term -> coinduct:thm -> layer:Datatype.t ->
  constructors:term list -> view_constructors:thm list -> case:term -> case_definition:thm -> Codata_view.t
(** [prove ~codata ~ty ~observation ~coinduct ~layer ~constructors
    ~view_constructors ~case ~case_definition] proves the view's theorems.
    [layer] is the layer datatype at the codata's parameters and the codata
    itself, [constructors] the view constructors at [ty] in declared order,
    with [view_constructors] their equations in the same order, quantified
    over their fields, and [case_definition] the equation of [case]. *)
