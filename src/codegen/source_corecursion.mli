(** Corecursive constructions presented by their observations.

    A function into a codata type is presented corecursively when the codata
    package states, for each observation [oᵢ] of its result, one checked
    equation [⊢ ∀x₁ … xₙ i₁ … iₖ. oᵢ (f x₁ … xₙ) i₁ … iₖ = rᵢ] over distinct
    variables. Two sources supply such equations, recognised by registry
    identity and theorem shape, never by name: a [cofun]'s copattern
    equations in its executable code entry, and a codata type's corecursor
    [unfold] with its computation laws.

    The equations say what every observation of [f x₁ … xₙ] is. The
    codata package's coinduction principle makes observations determine a
    value, so a native value whose layer computes the fields [rᵢ] stands for
    [f x₁ … xₙ]. Whether the construction is productive is not part of
    this receipt: the recursion account checks that every call of [f] in a
    field is guarded. *)

type field = private {
  observation : Source_codata.observation;
  indices : Graded.Kernel.term list;  (** The index variables, distinct from the parameters. *)
  body : Graded.Kernel.term;  (** [rᵢ], over the parameters and indices. *)
}

type t = private {
  constant : Graded.Kernel.term;  (** [f], at its actual type. *)
  codata : Source_codata.t;  (** The codata instance [f x₁ … xₙ] belongs to. *)
  parameters : Graded.Kernel.term list;  (** [x₁ … xₙ], distinct variables. *)
  fields : field list;  (** One for each observation, in declared order. *)
  equations : Graded.Kernel.thm;
      (** [⊢ ∀x₁ … xₙ. (∀i₁ … iₖ. o₁ (f x₁ … xₙ) i₁ … iₖ = r₁) ∧ …], the
          conjunction in observation order, closed. *)
}

val find : Graded.Theory.t -> Graded.Kernel.term ->
  (t, Problem.t list) result option
(** The corecursive presentation of an actual constant: [None] when the
    constant is neither a [cofun] whose copattern equations each observe it
    at distinct variables nor a registered corecursor, and an error when its
    equations do not cover each observation of its result exactly once. *)

val statement : t -> Graded.Kernel.term
(** The conclusion [equations] must have, rebuilt from the constant,
    parameters and fields. *)
