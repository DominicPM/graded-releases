(** Integers of any size: a natural number of {!Big_natural} with a sign.

    The coefficients of the polynomials the [ring] method normalises.  A
    value is kept in one form, so that two equal integers are structurally
    equal and hash alike, and one that fits a machine integer is computed
    with native arithmetic. *)

(** An integer. *)
type t

(** The integer 0. *)
val zero : t

(** The integer 1. *)
val one : t

(** The integer of a machine integer. *)
val of_int : int -> t

val to_int : t -> int option
(** The machine integer of a value, or [None] when it does not fit. *)

(** The integer of a natural number. *)
val of_natural : Big_natural.t -> t

val magnitude : t -> Big_natural.t
(** The absolute value. *)

val sign : t -> int
(** [-1], [0] or [1]. *)

(** Whether a value is 0. *)
val is_zero : t -> bool

(** Whether a value is 1. *)
val is_one : t -> bool

(** Whether a value is below 0. *)
val is_negative : t -> bool

(** Whether a value is divisible by two. *)
val is_even : t -> bool

val half : t -> t
(** The quotient by two, rounding toward zero. *)

(** The negation. *)
val neg : t -> t

(** The absolute value, as an integer. *)
val abs : t -> t

val to_z : step:(unit -> unit) -> t -> Z.t
(** The same integer as a Zarith integer, calling [step] once for each limb
    of its magnitude, or once for one that fits a machine integer
    ({!Big_natural.to_z}). *)

val of_z : step:(unit -> unit) -> Z.t -> t
(** The same integer from a Zarith integer, charged and bounded as
    {!Big_natural.of_z}. *)

(** The sum. *)
val add : t -> t -> t

(** [sub a b] is [a - b]. *)
val sub : t -> t -> t

(** The product. *)
val mul : t -> t -> t

(** The order of the integers: negative, zero or positive as the first is
    below, equal to or above the second. *)
val compare : t -> t -> int

(** Equality of values. *)
val equal : t -> t -> bool

val quotient_exact : t -> t -> t option
(** [quotient_exact a b] is [Some q] when [a = q b], and [None] when [b]
    is zero or does not divide [a]. *)

val residue : t -> Big_natural.t -> Big_natural.t
(** [residue a m] is the remainder of [a] on division by the positive
    modulus [m], in [\[0, m)]: negative values wrap around, so that the
    residue of [-1] is [m - 1].
    @raise Division_by_zero when [m] is zero. *)

val to_string : t -> string
(** The decimal digits, with a leading [-] when negative. *)

val hash : t -> int
(** A hash of every digit, so that integers that differ only in their high
    digits hash apart.  Equal integers hash alike. *)

val gcd : t -> t -> t
(** The greatest common divisor of the magnitudes, nonnegative, with
    [gcd a zero = |a|]. *)

val floor_div : t -> t -> t
(** [floor_div a b] is [⌊a / b⌋] for a positive [b].
    @raise Invalid_argument when [b] is not positive. *)

val ceil_div : t -> t -> t
(** [ceil_div a b] is [⌈a / b⌉] for a positive [b].
    @raise Invalid_argument when [b] is not positive. *)

val min : t -> t -> t

val max : t -> t -> t
