(** Natural numbers of any size.

    A number is an array of {e limbs}, its digits in base [2 ^ 30], least
    significant first, with no leading zero limb, so that zero is the empty
    array: equal numbers are structurally equal.  A limb and the product of
    two limbs fit a machine integer with room for a carry, which is what
    lets the schoolbook algorithms here run on native arithmetic.  The
    module depends on nothing else.

    The automation computes with these numbers only to choose what a proof
    then checks: the coefficients of a polynomial, the modulus of a finite
    ring, a difference or a quotient.  Nothing computed here is trusted, and
    the kernel does every sum and product a theorem states, on the numeral
    itself.  A numeral is written in binary, its lowest digit outermost,
    so a number is read from a numeral and written back as its binary digits
    ({!of_bits}, {!bits}). *)

type t
(** A natural number. *)

exception Limit_exceeded
(** An operand, result, binary input or prospective scratch allocation exceeds
    the current coefficient allowance. It is a resource refusal, not a result. *)

val with_limits : max_bits:int -> step:(unit -> unit) -> (unit -> 'a) -> 'a
(** Scope a coefficient bit bound and cancellation/work callback to this domain.
    Arithmetic operands and normalised results are checked; limb allocations are checked
    before allocation, allowing one scratch limb for carries and division.
    Conservative scratch bounds may refuse an operation whose result would fit.
    Binary input lists are bounded before allocation, including trailing zeros.
    Limb loops poll at least every 64 iterations and multiplication/division
    additionally poll each outer iteration. Callback exceptions propagate.
    Arithmetic inside a callback remains size-bounded but does not recursively
    invoke callbacks, so diagnostics may safely format a coefficient.
    Nested scopes retain the tighter bound and poll both callbacks. Every exit
    restores the enclosing policy before exception reporting. Outside a scope,
    arithmetic keeps its unbounded behaviour and has no prover dependency.
    @raise Invalid_argument if [max_bits] is not positive. *)

val zero : t

val one : t

val is_zero : t -> bool

val is_one : t -> bool

val is_even : t -> bool
(** Whether the lowest binary digit is not set; zero is even. *)

val of_int : int -> t
(** The number of a non-negative machine integer.
    @raise Invalid_argument on a negative integer. *)

val to_int : t -> int option
(** The machine integer of a number, or [None] when it does not fit. *)

val of_bits : bool list -> t
(** The number of binary digits, least significant first; trailing zero
    digits are allowed. *)

val bits : t -> bool list
(** The binary digits of a number, least significant first, ending in a
    set digit; zero has none. *)

val to_z : step:(unit -> unit) -> t -> Z.t
(** The same number as a Zarith integer, in one pass over its limbs, calling
    [step] once for each limb. *)

val of_z : step:(unit -> unit) -> Z.t -> t
(** The same number from a nonnegative Zarith integer, in one pass, calling
    [step] once for each limb it makes; a number beyond the current
    coefficient allowance raises {!Limit_exceeded} before its limbs are
    made.
    @raise Invalid_argument for a negative number. *)

val bit_length : t -> int
(** The number of binary digits: [0] for zero, else [⌊log₂ n⌋ + 1]. *)

val of_string : string -> t
(** A number from its decimal digits, of any length.
    @raise Failure on an empty string or a character that is not a digit. *)

val to_string : t -> string
(** The decimal digits of a number. *)

val compare : t -> t -> int

val equal : t -> t -> bool

val hash : t -> int
(** A hash of every limb, so that numbers that differ only in their high
    digits hash apart.  Equal numbers hash alike. *)

val add : t -> t -> t

val sub : t -> t -> t
(** [sub a b] is [a - b] for [b ≤ a].
    @raise Invalid_argument when [b > a]. *)

val mul : t -> t -> t

val shift : t -> t
(** Twice the number. *)

val half : t -> t
(** The number without its lowest binary digit: the integer quotient by two. *)

val divmod : t -> t -> t * t
(** The quotient and the remainder of a number by a positive divisor, by
    long division in base [2 ^ 30] (Knuth's algorithm D).  A zero divisor has
    no quotient and raises [Division_by_zero]. *)

val gcd : t -> t -> t
(** The greatest common divisor, with [gcd a zero = a]. *)

val pow : t -> int -> t
(** [pow a n] is [a] to the [n]th power, by repeated squaring.
    @raise Invalid_argument on a negative exponent. *)
