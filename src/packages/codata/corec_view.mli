(** [cofun] equations in constructor form, [f x₁ … xₙ = R], for codata
    declared with constructors.

    Such an equation says what [f x₁ … xₙ] is rather than what its view is,
    so it is read as the observation [T.view (f x₁ … xₙ) = R'], where [R']
    is [T.view R] with the view carried inward: through a view constructor,
    [T.view (C ys) = T.layer.C ys], and through the branches of a case
    analysis, of the codata or of a datatype, until it meets a term of
    neither kind. Each step is proved, so [⊢ T.view R = R'], and [R'] has
    the shape whose guardedness the corecursion package checks: a recursive
    call stands as a field of a layer constructor. Once the function is
    defined by its observations, the equations as written follow from them
    by extensionality. *)

open Kernel

val observe : Syntax_context.t -> Corec_spec.t -> (Corec_spec.t * Codata_view.t) option
(** [observe syntax spec] is [None] when every equation of [spec] observes
    the function, and otherwise [spec] with each equation in constructor
    form replaced by its observation, together with the view of the codata
    it returns. Equations of both kinds in one [cofun], or in constructor
    form into codata without constructors, are refused. *)

val restate : Syntax_context.t -> Codata_view.t -> thm list -> thm list
(** [restate syntax view equations] proves, from each observation equation
    [⊢ ∀xs. gs ⇒ T.view (f ps) = R'] of a function defined from equations in
    constructor form, the equation [⊢ ∀xs. gs ⇒ f ps = R] it was carried
    from: one for each equation, which for overlapping patterns are those of
    the completed patterns rather than the equations as written. *)
