(** Closed natural-number evidence for a checked evaluator, supplied by a
    reflection interface rather than found among the caller's imports.

    A reflective procedure computes in the kernel over numerals: widths,
    wire numbers, moduli [2 ^ w] and their remainders. The numeral evaluator
    ({!Evaluation}) certifies such arithmetic in binary only by the laws it
    can see; without them {!Computation} falls back to the operations' own
    equations, which recurse in unary, so that [2 ^ 16] alone takes 65536
    steps. A goal's theory need not import the theories registering those
    laws, since imports are not transitive. An interface therefore supplies
    them itself, as closed facts and closed operations, and its evaluator
    uses exactly these, whatever the caller imports.

    The interface binds the prelude operations of the naturals by term roles,
    each a prelude operation at one closed dictionary: [natural_zero],
    [natural_one], [natural_add] and [natural_multiply], and optionally
    [natural_quotient], [natural_remainder], [natural_le] and [natural_less].
    Its facts whose roles start with [natural_] are the laws, each
    conjunction split into its clauses, among which the successor law
    [Suc n = n + 1] must occur. A closed scalar test among them, a law whose
    left side is an operation on two naturals at a type other than [ℕ] and
    [prop] with a closed right side, is the evaluator's auxiliary rewriting. *)

open Kernel

type t
(** Checked natural evidence: the closed dictionaries, the laws and their
    scalar tests. *)

exception Refused of string
(** A role or fact that does not have the form described, named. *)

val create :
  control:Search_control.t -> signature:signature -> roles:(string * term) list ->
  facts:(string * thm) list -> t
(** [create ~control ~signature ~roles ~facts] reads the evidence of an
    interface's roles and facts, charging each inspected role to [control].
    @raise Refused when a required role is missing, a role is not its
    prelude operation at one closed dictionary, or the laws lack the
    successor law. *)

val successor_head : t -> string
(** The name of the successor constant. A rewriting that should keep unary
    naturals in constructor form deletes its rules. *)

val environment : work:int -> Computation.environment -> t -> Computation.environment
(** The environment that certifies natural arithmetic by the evidence alone:
    the class resolver finds the bound dictionaries first, the numeral
    evaluator uses the laws and no others, with no ancestry to widen to, its
    auxiliary simpset is the scalar tests within [work] steps, and the
    computation simpset no longer rewrites successors. Everything else is
    the given environment's. *)
