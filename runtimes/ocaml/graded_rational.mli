(** Exact integer and rational target bindings for explicitly contracted Graded
    exports. These functions use Zarith and are outside the Graded kernel. *)

exception Limit_exceeded
(** A scoped coefficient or intermediate bit allowance was exceeded. This
    exception never denotes an arithmetic result or a proof-search answer. *)

val with_limits : max_bits:int -> max_intermediate_bits:int ->
  step:(unit -> unit) -> (unit -> 'a) -> 'a
(** Run with explicit bit allowances for incoming and retained integers,
    naturals, and rational numerators/denominators, and separately for arithmetic
    intermediates. Calls outside a scope retain their ordinary unbounded exact
    behaviour, and charge the work hook of a native solver's scope, where one
    is installed, by the size of their operands, as the {!Unlimited}
    operations do. Both caps must be positive and the intermediate cap at least the
    coefficient cap; invalid caps are rejected before installing a scope.

    Operations poll [step] before substantial arithmetic and after allocation.
    Multiplication and addition bounds are conservative and can refuse a
    calculation whose exact reduced answer would fit. Rational arithmetic first
    cancels common factors; no truncation, saturation or approximate value is
    returned. These are magnitude bounds, not a bound on total live GMP memory.

    A nested scope polls its caller's work hook and then its own, and
    tightens both bit caps, so a callee can neither reset its caller's budget
    nor escape its own. Arithmetic within a work callback remains
    magnitude-bounded but does not recursively invoke any scope's callback;
    the polling guard is shared by nested scopes and cleared before a callback
    fault is rethrown. Scopes are domain-local and not inherited by spawned domains.
    Every exit restores the previous scope before exception bookkeeping,
    including cancellation, callback faults and memory exhaustion. Such
    exceptions propagate unchanged, with their backtraces. *)

(** The target representation of a source integer. *)
type integer = Z.t

(** The target representation of a source natural. Values are nonnegative. *)
type natural

(** A finite rational with a positive, reduced denominator. *)
type rational

(** [natural_of_integer z] returns [None] for a negative input. *)
val natural_of_integer : integer -> natural option
val integer_of_natural : natural -> integer

(** Total arithmetic on nonnegative arbitrary-precision naturals. Subtraction
    and predecessor truncate at zero; division by zero returns [(zero, input)]. *)
val zero_natural : natural
val successor_natural : natural -> natural
val predecessor_natural : natural -> natural
val add_natural : natural -> natural -> natural
val subtract_natural : natural -> natural -> natural
val multiply_natural : natural -> natural -> natural
val equal_natural : natural -> natural -> bool
val less_equal_natural : natural -> natural -> bool
val divide_remainder_natural : natural -> natural -> natural * natural

(** Parse nonnegative decimal digits, returning [None] for invalid input. *)
val natural_of_decimal : string -> natural option

(** [natural_literal digits] constructs a generated literal. Its input must be
    nonempty decimal digits; use [natural_of_decimal] for untrusted strings. *)
val natural_literal : string -> natural

(** [natural_of_small n] constructs a generated literal small enough for an
    [int] without parsing. Its input must be nonnegative. *)
val natural_of_small : int -> natural

(** [natural_is_small n] is whether [n] fits in an [int], which Zarith holds
    as that [int] itself, unboxed. Generated code that computes on such
    naturals inline asks the runtime, so that the one place that knows the
    representation is this module. *)
val natural_is_small : natural -> bool

(** [natural_to_small n] is [n] as an [int] when [natural_is_small n], and
    meaningless otherwise. *)
val natural_to_small : natural -> int

(** [natural_low_bits n] is [n] modulo two to the 64, as the bit pattern of
    an [int64]: the native reading of a natural into fixed-width storage. *)
val natural_low_bits : natural -> int64

(** [natural_index n] is [n] as an index into an array, or [None] when it is
    larger than every [int]. *)
val natural_index : natural -> int option

(** [natural_slot n] is [n] as an index into an array, or [max_int], which
    no array reaches, when it is larger than every [int]. *)
val natural_slot : natural -> int

(** [natural_of_index i] is the natural a nonnegative index denotes. *)
val natural_of_index : int -> natural

(** Decimals of naturals, integers and rationals, as term codecs write and
    read numerals ([Term_view]): digits, after a minus sign when negative,
    and for a rational with a denominator other than one, a slash and the
    digits of that denominator. The rational is in lowest terms; reading
    accepts any positive denominator and reduces. Reading refuses any other
    text with [Invalid_argument]. Neither consults the domain's
    {!with_limits} scope. *)
val natural_decimal : natural -> string
val integer_decimal : integer -> string
val integer_of_decimal : string -> integer
val rational_decimal : rational -> string
val rational_of_decimal : string -> rational

(** The natural operations above without exact-arithmetic limits, for
    generated programs whose budget and cancellation are enforced at loop
    heads.

    Each has the meaning and the truncating and division-by-zero conventions
    of its namesake above, but none consults the domain's {!with_limits}
    scope: none polls, and none refuses a large operand or result with
    {!Limit_exceeded}. A generated program using them calls its work hook,
    [Solver_control.step], at the head of every loop and recursive call; the
    hook is where a budget is charged and where cancellation raises. An
    operation whose operands exceed one limb, 2^64 in magnitude, also
    charges the hook through [Solver_control.charge], so that a budget of
    steps bounds the time that large numbers take: a quarter, rounded up,
    of the wider operand's limbs beyond one for an addition, subtraction,
    comparison or negation, and of the product of the operands' limbs less
    one for a multiplication, a division, or a rational operation, which
    takes greatest common divisors to reduce its result. Between two hooks
    the work is therefore bounded by the program's straight-line code and a
    charge for every large operand. Outside a solver's scope the charge
    does nothing. A profile that selects these operations must state this
    contract and select the hook.

    The integer and rational operations likewise have the meaning of their
    monitored namesakes below, including the total conventions of division
    by zero.

    An operation on values that fit in an [int] takes an inline fast path
    that leaves Zarith alone, testing the native result for overflow before
    trusting it; any other value falls back to Zarith. A rational operation
    takes its fast path when both parts of each operand are below 2^30 in
    magnitude on a 64-bit host, so that every cross product and every sum of
    two fits in an [int]; it reduces its result by a native greatest common
    divisor. The naturals, integers and rationals are those of this module,
    so values pass freely between programs using these operations and the
    monitored ones. *)
module Unlimited : sig
  val successor_natural : natural -> natural
  val predecessor_natural : natural -> natural
  val add_natural : natural -> natural -> natural
  val subtract_natural : natural -> natural -> natural
  val multiply_natural : natural -> natural -> natural
  val equal_natural : natural -> natural -> bool
  val less_equal_natural : natural -> natural -> bool
  val divide_remainder_natural : natural -> natural -> natural * natural
  val natural_literal : string -> natural
  val natural_of_small : int -> natural
  val natural_is_small : natural -> bool
  val natural_to_small : natural -> int
  val natural_low_bits : natural -> int64
  val natural_index : natural -> int option
  val natural_slot : natural -> int
  val natural_of_index : int -> natural
  val integer_of_natural : natural -> integer
  val add_integer : integer -> integer -> integer
  val multiply_integer : integer -> integer -> integer
  val negate_integer : integer -> integer
  val equal_integer : integer -> integer -> bool
  val less_equal_integer : integer -> integer -> bool
  val magnitude_integer : integer -> natural
  val natural_part_integer : integer -> natural
  val euclidean_quotient_integer : integer -> integer -> integer
  val euclidean_remainder_integer : integer -> integer -> integer
  val floored_quotient_integer : integer -> integer -> integer
  val floored_remainder_integer : integer -> integer -> integer
  val add : rational -> rational -> rational
  val negate : rational -> rational
  val subtract : rational -> rational -> rational
  val multiply : rational -> rational -> rational
  val reciprocal : rational -> rational
  val divide : rational -> rational -> rational
  val compare : rational -> rational -> int
  val equal : rational -> rational -> bool
  val less : rational -> rational -> bool
  val less_equal : rational -> rational -> bool
  val floor : rational -> integer
end

(** [make numerator denominator] is a host-facing constructor; it returns
    [None] when the denominator is zero. It is not a source division operation. *)
val make : integer -> natural -> rational option

(** [from_representative numerator denominator_code] is total: it represents
    [numerator / (denominator_code + 1)] as in the Graded quotient. *)
val from_representative : integer -> natural -> rational

(** [of_representative (numerator, denominator_code)] is
    [from_representative numerator denominator_code]: it takes the Graded
    representative pair, as the source quotient projection does. *)
val of_representative : integer * natural -> rational
val from_integer : integer -> rational
val numerator : rational -> integer
val denominator : rational -> natural

val add_integer : integer -> integer -> integer
val multiply_integer : integer -> integer -> integer
val negate_integer : integer -> integer

(** The additive and multiplicative units of the source integers. *)
val zero_integer : integer
val one_integer : integer

(** Exact equality and magnitude on arbitrary-precision integers. *)
val equal_integer : integer -> integer -> bool
val magnitude_integer : integer -> natural

(** The natural part of an integer: the integer itself when it is
    nonnegative, and zero otherwise. *)
val natural_part_integer : integer -> natural

(** Total Euclidean integer division. At divisor zero the quotient is zero and
    the remainder is the dividend. Otherwise [a = b * q + r] with
    [0 <= r < abs b]. *)
val euclidean_quotient_integer : integer -> integer -> integer
val euclidean_remainder_integer : integer -> integer -> integer

(** Total floored integer division. At divisor zero the quotient is zero and
    the remainder is the dividend. Otherwise [a = b * q + r], with
    [0 <= r < b] for positive [b] and [b < r <= 0] for negative [b]. *)
val floored_quotient_integer : integer -> integer -> integer
val floored_remainder_integer : integer -> integer -> integer

(** Exact nonstrict integer comparison. *)
val less_equal_integer : integer -> integer -> bool

val zero : rational
val one : rational
val add : rational -> rational -> rational
val multiply : rational -> rational -> rational
val negate : rational -> rational
val subtract : rational -> rational -> rational

(** Zero maps to zero, matching Graded's total inverse. *)
val reciprocal : rational -> rational

(** Division by zero returns zero, matching Graded's total division. *)
val divide : rational -> rational -> rational

(** Exact comparison: negative, zero or positive according to the order. *)
val compare : rational -> rational -> int

val equal : rational -> rational -> bool
val less : rational -> rational -> bool
val less_equal : rational -> rational -> bool

(** The greatest integer at most a rational. *)
val floor : rational -> integer

(** The reduced code of a rational: its numerator and the predecessor of its
    positive denominator, in lowest terms, as the source quotient codes it. *)
val lowest_code : rational -> integer * natural

(** A rational in lowest terms: every runtime rational is reduced already. *)
val in_lowest_terms : rational -> rational
