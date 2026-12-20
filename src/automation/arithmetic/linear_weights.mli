(** Bounded, passive conversion of rational weight proposals into the existing
    integer linear-certificate language. No native verdict creates a theorem. *)

type limits = {
  max_inputs : int;
  max_variables : int;
  max_terms : int;
  max_weights : int;
  max_bits : int;
  max_intermediate_bits : int;
}
(** Explicit invocation allowances. [max_terms] bounds both all input terms
    and the cumulative terms selected by positive weights, counting duplicate
    selections. [max_bits] bounds input coefficients, positive rational weight
    numerators and denominators, reduced integer multipliers, and the final
    inconsistent constant. Products and sums in intermediate certificate facts
    may reach [max_intermediate_bits]; they need not fit [max_bits]. All counts
    are nonnegative; bit caps are positive and the intermediate cap is at least
    [max_bits]. *)

exception Invalid_certificate of string
(** Malformed weights, indices, or a proposed combination which is not an
    inconsistent constant. This is not a proof-search/cache miss. *)

exception Beyond_allowance of string
(** A proposal or its inputs exceed an allowance of the invocation's
    {!limits}, with the allowance exceeded. It refuses that proposal alone:
    the request's own step budget, memory budget and cancellation remain
    {!Search_control.Resource_limit} and {!Search_control.Cancelled}, which
    end the method that met them, so a caller can tell the two apart by
    type. *)

val validate_limits : limits -> unit
(** Validate all count and bit allowances without installing a scope or
    invoking a callback. @raise Invalid_argument for malformed limits. *)

val integer : control:Search_control.t -> limits:limits -> Z.t -> Big_integer.t
(** The integer of a number that generated code proposes, read bit by bit
    under the coefficient allowance [limits.max_bits], each bit charged to
    the control, as the weights of {!of_weights} are read.
    @raise Beyond_allowance beyond the allowance.
    @raise Invalid_argument for invalid limits. *)

val snapshot_inputs : control:Search_control.t -> limits:limits -> variables:int ->
  inputs:Linear_form.constraint_ array -> Linear_form.constraint_ array
(** Bound counts before copying the numeric array, then validate its variable
    ranges, aggregate term count and coefficient magnitudes. Native encoders
    can use this same preflight before allocating their own representations.
    Array entries in the result may be replaced without modifying the caller's
    array; their numeric contents are immutable. Callers must not mutate the
    input array concurrently during capture. No callback or input array is
    retained after this invocation. Cancellation and callback faults propagate;
    coefficient exhaustion raises {!Beyond_allowance}. *)

val of_weights : control:Search_control.t -> limits:limits -> variables:int ->
  inputs:Linear_form.constraint_ array -> (int * Graded_rational.rational) list ->
  Linear_certificate.refutation
(** Snapshot and validate the exact original [form ≥ 0] (or strict) inputs.
    Original input indices are preserved. Weights must be nonnegative; zero
    weights contribute neither a constraint nor strictness. Positive rational
    denominators are cleared and their common integer multiplier cancelled.

    Input/variable count checks precede snapshot allocation and dense
    bookkeeping. Sparse ranges and each selected contribution's term allowance
    are checked before decoding its bits; all decoding precedes LCM products.
    Balanced owner-checked combinations avoid a left-fold merge amplification.
    Only selected numeric inputs survive in the returned recipe; work callbacks
    and the whole input array do not. Caller-owned inputs must not be mutated
    concurrently while their snapshot is captured.

    The result is UNTRUSTED proof data. The caller must replay it against its
    actual current input theorems and carrier laws, then certify the resulting
    kernel theorem, including its grade, hypotheses and nominal signature.
    No model/satisfiable verdict is accepted here. Cancellation, callback faults,
    OOM and stack exhaustion propagate; local magnitude exhaustion raises
    {!Beyond_allowance}. Outer limits remain authoritative.
    @raise Invalid_argument for invalid limits. *)
