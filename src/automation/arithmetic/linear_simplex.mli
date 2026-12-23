(** Bounded passive use of the monitored generated LRA proposal ABI.
    No generated answer constructs a theorem or establishes satisfiability. *)

module type Backend = sig
  type 'a literal = Positive of 'a | Negative of 'a
  type ('a, 'b) constraint_type = {form : ('a * 'b) list; strict : bool; bound : 'b}
  type 'a array
  type model
  module Arrays : sig val of_list : 'a list -> 'a array end
  module Logic : sig module Propositional : sig module CNF : sig module Verdict : sig
    type ('a, 'b, 'c) verdict = Consistent of 'a | Conflict of 'b literal list * 'c | Unknown
  end end end end
  val propose_rational : Graded_rational.natural -> Graded_rational.natural ->
    (Graded_rational.natural, Graded_rational.rational) constraint_type array ->
    Graded_rational.natural literal list ->
    (model, Graded_rational.natural,
     (Graded_rational.rational * Graded_rational.natural literal) list) Logic.Propositional.CNF.Verdict.verdict
end
(** Exact data and entry shape of the monitored generated LRA proposal export.
    The backend must poll {!Solver_control.step}; the generated implementation
    does so. No kernel facts, contexts or resolvers enter this interface. *)

type limits = {
  weights : Linear_weights.limits;
  fuel : int;
  max_tableau_variables : int;
  max_fill_terms : int;
}
(** Explicit invocation bounds in addition to the shared input/weight limits.
    [fuel] bounds repair steps, including stale heap entries. The original variables plus
    one slack per retained row must fit [max_tableau_variables]; the possible sparse
    fill reservation [rows * (variables + rows)] must fit [max_fill_terms],
    checked without multiplication overflow before backend array construction.
    Input/term/magnitude allowances still bound all original inputs before
    bounded duplicate and dominated positive-parallel row selection.
    Every count is nonnegative. Work is bounded by a local allowance derived
    from the fuel and tableau; persistent histories and scalar magnitudes are
    also bounded by the caller's controls; this is not a process-RSS bound. *)

val default_limits : limits
(** The admission and search limits used by both linear arithmetic and the
    rational relaxation of integer constraints. *)

val admissible : control:Search_control.t -> limits:limits -> variables:int ->
  inputs:Linear_form.constraint_ array -> (unit, string) result
(** A bounded routing preflight for the explicit generated LRA resource profile.
    [Error reason] on count, scalar or possible-fill excess, before invoking
    the backend, saying which limit the problem exceeds. It is not an
    input-correctness check or a failed generated
    attempt: {!Make.proposal} still validates the exact input map itself.
    A raw dimension excess may be admitted after bounded parallel-row selection.
    Caller faults, cancellation and actual work exhaustion propagate; no
    exception is caught or converted into an admission decline. *)

module Make (_ : Backend) : sig
  val proposal : control:Search_control.t -> limits:limits -> variables:int ->
    inputs:Linear_form.constraint_ array -> Linear_certificate.cert option
  (** Capture a bounded numeric snapshot, encode [sum a*x + c >= 0] as
      [sum (-a)*x <= c] with unchanged strictness, and assign precisely the
      positive IDs for the retained rows. Positive primitive variable parts
      are grouping keys only: exact rational boundary comparisons retain the
      strongest row in each direction, strict ahead of nonstrict at equality;
      true constant rows are omitted. Opposite directions remain distinct.
      Selected rows are exported in increasing order of their constant terms,
      preserving input order for ties. Their bounds are neither divided nor
      rounded. Returned dense IDs map back to the exact chosen
      original hypotheses with unchanged weights before {!Linear_weights}
      checks the original combination. Genuine [Unknown] and [Consistent]
      answers return [None]; models are discarded without proof authority.

      A conflict must carry only in-range negative clause IDs, positive
      certificate IDs negated by that clause, nonnegative weights and bounded
      counts/magnitudes. {!Linear_weights} then clears denominators and checks
      the exact original weighted combination. Malformed conflicts raise
      {!Linear_weights.Invalid_certificate}; no fault becomes a search miss.
      The resulting numeric DAG still requires the owning arithmetic kernel
      replay and original-goal certification. No backend is selected globally.

      The search runs under {!Search_control.bounded_proposal}. It charges the
      proof budget one step and the size of the retained rows and tableau, and
      draws its own work from a deterministic allowance proportional to the
      number of slots, the input size and [fuel] times the tableau's entries. Exhausting that
      allowance is an ordinary [None]. Selecting the rows and building the
      returned certificate still charge the proof budget for each step.

      Backend work and exact-arithmetic scopes retain outer controls and restore
      them on every exit. Cancellation, OOM, stack exhaustion and foreign
      callback faults propagate unchanged; exceeding a count or scalar
      allowance of [limits] raises {!Linear_weights.Beyond_allowance}. No completed invocation
      retains a callback or whole input array. A scalar-cap exception from the
      scoped backend itself denotes local exhaustion and becomes that resource
      refusal; a caller control callback raising the same exception retains its
      original identity. Generated ordinal and fuel arithmetic share the scalar
      magnitude allowance, so these values must fit it as well. *)
end
