(** Operations specified on quotient representatives.

    The quotient package defines an operation out of a quotient by unique
    specification from a respectful function on representatives, so the
    kernel records its specification as one closed equation
    [⊢ ∀x₁ … xₙ. f a₁ … aₙ = r], each [aᵢ] a projection [q xᵢ] or a variable
    [xᵢ]. That equation holds at every representative, so an implementation
    presenting each quotient value by one of its representatives may compute
    [f] as [r] on them: the representative it returns is a representative of
    the result. The equation is recognised by its shape in the kernel's
    record of the constant, never by a name; its respectfulness was the
    package's obligation and is not needed again here. *)

type input =
  | Projected of Source_quotient.t * Graded.Kernel.term
      (** [q x]: the quotient at this instance and the representative variable. *)
  | Direct of Graded.Kernel.term  (** A variable of its own type. *)

type t = private {
  source : Graded.Kernel.term;
      (** The actual constant applied to its closed fixed prefix, if any. *)
  law : Graded.Kernel.thm;
      (** [⊢ ∀x₁ … xₙ. source a₁ … aₙ = result], closed, the variables in
          application order. *)
  inputs : input list;  (** [a₁ … aₙ]: at least one is projected. *)
  result : Graded.Kernel.term;  (** [r], over the variables [x₁ … xₙ]. *)
}

val find : ?world:Graded.World.t -> ?dispatch:(Graded.Kernel.term -> Graded.Kernel.thm option) ->
  Graded.Theory.t -> Graded.Kernel.term -> t option
(** The specification of an actual constant, or of one applied to a closed
    fixed prefix such as a dictionary, when it is such a lifting equation:
    a single equation whose fixed arguments are quantified variables and whose
    remaining arguments are distinct quantified variables, each bare or under
    a visible quotient's projection, at least one projected. The prefix
    instantiates its variables. [dispatch] rewrites the result, as by
    {!Source_normalisation.dispatch_conversion}, so that an instance operation
    in it computes by its instance's equations. [None] for every other
    constant, and when the equation is not admitted in the selected world. *)

val variables : t -> Graded.Kernel.term list
(** The representative and direct variables [x₁ … xₙ], in application order. *)
