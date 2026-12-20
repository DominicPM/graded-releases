(** Certificates of infeasibility for linear constraints, shared by
    Fourier–Motzkin elimination ({!Fourier_motzkin}) and the omega test
    ({!Omega_search}).

    A search derives constraints [form ≥ 0] (or [> 0]) from those it is
    given, and each derived constraint carries how it follows: a nonnegative
    combination of others plus a nonnegative constant, or a division of one
    by a common divisor of its coefficients.  A refutation ends in a false
    constant, possibly after case splits [e ≤ i ∨ i < e] on a linear
    expression.  Every step is one a client can replay with its own
    inference rules — adding, scaling, tightening over the integers and
    splitting by totality — which is why no step introduces a variable or a
    quantifier, and why nothing a search says is trusted.

    {2 Eliminating a variable}

    The step both searches share is the {e real shadow}: a lower bound
    [a ⋅ x + l ≥ 0] and an upper bound [-b ⋅ x + u ≥ 0] of a variable, with
    [a, b > 0], combine to [b ⋅ (a ⋅ x + l) + a ⋅ (-b ⋅ x + u) = b ⋅ l + a ⋅ u ≥
    0], without [x]; dividing both multipliers by [gcd a b] keeps the
    coefficients small.  Over the rationals the real shadows of all pairs
    are exactly the projection of the constraints, which is why
    Fourier–Motzkin elimination is complete there. *)

module Z = Big_integer

type builder
(** The numbering of the certificates of one search. *)

type cert = private { id : int; fact : Linear_form.constraint_; step : step; owner : builder }
(** A derived constraint and how it follows.  A certificate shares its
    parts, and the [id] numbers them within their [owner].  Parts must belong
    to the same builder as the step that uses them. *)

and step =
  | Hypothesis of int
      (** A given constraint, or the hypothesis of a case split, by its
          number. *)
  | Combination of (Z.t * cert) list * Z.t
      (** [Σ kᵢ ⋅ cᵢ + slack] for positive multipliers [kᵢ] and a
          nonnegative constant [slack]; strict when a part is. *)
  | Tightened of Z.t * cert
      (** A non-strict constraint divided by [g > 1], which divides its
          variables' coefficients, with its constant rounded down. *)

type refutation =
  | Absurd of cert  (** A false constant. *)
  | Cases of {
      form : Linear_form.t;
      bound : Z.t;
      below : int;
      above : int;
      if_below : refutation;
      if_above : refutation;
    }
      (** A split on a linear expression: the hypothesis numbered [below] is
          [bound - form ≥ 0], with which [if_below] refutes; [above] is
          [form - bound - 1 ≥ 0], for [if_above]. *)

(** {1 Building certificates} *)

val builder : unit -> builder

val hypothesis : builder -> int -> Linear_form.constraint_ -> cert
(** A given constraint, or a case's hypothesis, with its nonnegative number.
    @raise Invalid_argument if the number is negative. *)

val combine : builder -> ?slack:Z.t -> (Z.t * cert) list -> cert
(** [Σ kᵢ ⋅ cᵢ + slack].
    @raise Invalid_argument on a multiplier that is not positive, a
    negative slack, no parts, or a part made by another builder. *)

val tighten : builder -> Z.t -> cert -> cert
(** The constraint divided by [g > 1].
    @raise Invalid_argument on a strict constraint, a [g] no greater than one,
    a [g] that does not divide its coefficients, or a part made by another
    builder. *)

val real_shadow : builder -> Linear_form.Variable.t -> cert -> cert -> cert
(** [real_shadow b x lower upper] for a constraint [lower] in which [x] has
    a positive coefficient and one [upper] in which it has a negative one:
    their combination without [x], by multipliers with no common factor.
    @raise Invalid_argument when the signs are not so or either part was made
    by another builder. *)

val node : builder -> Linear_form.constraint_ -> step -> cert
(** A certificate whose constraint the caller states: the omega test's
    modular substitution states a combination over a variable it has
    defined, which equals the combination once the definition is expanded.
    The other builders compute the constraint from the step.
    The step must use a nonnegative hypothesis number, a nonempty combination
    with positive multipliers and nonnegative slack, or a valid tightening.
    @raise Invalid_argument if the step is malformed, a part belongs to a
    different builder, or the numbering is exhausted. *)
