(** Fourier–Motzkin elimination with certificates.

    The search behind the [arith] method.  It works on linear constraints
    ({!Linear_form.constraint_}, [form ≥ 0] or [form > 0]) and knows nothing
    of terms or theorems: it finds a derivation of an evidently false
    constant constraint, such as [-1 ≥ 0], from the constraints it is given,
    and returns that derivation as a certificate ({!Linear_certificate}) for
    the caller to replay through the kernel.  Nothing it says is trusted; a
    wrong certificate is caught by the replay.

    Each variable is eliminated by its {e real shadow}
    ({!Linear_certificate.real_shadow}), every lower bound paired with every
    upper bound, the step the omega test also eliminates by; this search
    takes it for every variable, with no dark or grey shadow.  Over the
    rationals that is complete: a set of strict and non-strict constraints
    has no rational solution exactly when a certificate is found.  Over the
    integers each derived constraint is also {e tightened} — divided by the
    greatest common divisor of its variables' coefficients, with the
    constant rounded down — which refutes, for instance, [2 ⋅ x = 1].  That
    is sound but not complete for the integers; {!Omega_search} decides
    them.

    Coefficients are integers of any size, so no constraint is lost to
    overflow. *)

type outcome =
  | Refuted of Linear_certificate.cert  (** A false constant, with its derivation. *)
  | Exhausted
      (** Every variable was eliminated without a false constant: over the
          rationals the constraints have a solution, and over the integers
          the search found no refutation, which proves nothing. *)
  | Gave_up of string  (** The search stopped short of an answer, and why. *)

val default_limit : int
(** The default maximum number of distinct retained variable parts. *)

val refute : ?limit:int -> step:(unit -> unit) -> integer:bool -> Linear_form.constraint_ list -> outcome
(** The elimination of the constraints, numbered by their position as the
    hypotheses of the certificate.  With [~integer:true] the inputs must be
    non-strict, as they are after [x < y] is read as [x + 1 ≤ y], and every
    constraint is tightened.  Of the constraints with one variable part only
    the strongest is kept.  [limit] bounds the number kept at once
    (positive, default 4000), including during pair generation; beyond it
    the search gives up.  [step] charges search work and polls cancellation,
    including redundant generated pairs; exceptions it raises propagate to
    the caller. *)
