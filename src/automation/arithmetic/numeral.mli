(** Binary numerals, as the arithmetic methods read, write and reduce them.

    A positive number is written in [Prelude.Num] by its binary digits, the
    lowest outermost: [One] is one, [Bit0 k] is twice [k] and [Bit1 k] twice
    [k] plus one, so [Bit0 (Bit1 One)] is six.  A carrier's numeral
    [numeral k] is the number [k] at the carrier.  This module is what the
    methods share about them: reading a numeral's digits and value, writing
    a number's numeral, and proving the residue of a numeral modulo a
    vanishing one.

    The sums and products of numerals themselves are proved by two engines,
    because they rest on different laws: [ring] proves
    [C(a) + C(b) = C(a + b)] at the carrier, from the laws of [numeral]
    alone, as low in the library as a semiring has numerals; [evaluate]
    proves [add a b = c] of the digits, by the digit equations of
    [Prelude.Num], and carries it to the carrier by the registered laws
    [numeral (a + b) = numeral a + numeral b].  Both recurse on the binary
    digits, never in unary, and charge each digit to the search control.
    {!residue} is written once, over either engine's sums and products. *)

open Kernel

(** {1 Digits} *)

type digits = { one : term; bit0 : term; bit1 : term }
(** The constructors [One], [Bit0] and [Bit1], as constant terms. *)

val digits : signature -> digits option
(** The constructors of the signature, when it has [Prelude.Num]. *)

val of_bits : digits -> bool list -> term
(** The numeral with the given binary digits, lowest first, the last of
    them a one.  @raise Invalid_argument on an empty list, which is zero. *)

val term : digits -> Big_natural.t -> term
(** The numeral of a positive number.  @raise Invalid_argument on zero. *)

val bits : digits -> term -> bool list option
(** The binary digits of a numeral, lowest first, or [None] for a term
    that is not built by the constructors alone. *)

val value : digits -> term -> Big_natural.t option
(** The number a numeral stands for. *)

val machine_value : control:Search_control.t -> digits -> term -> int option
(** Read a positive machine-sized numeral, charging each digit. Stop after
    at most the machine's value-bit count, without constructing a big number
    or traversing an oversized numeral's remaining digits. *)

(** {1 Residues} *)

type arithmetic = {
  numeral : Big_natural.t -> term;  (** [C(k)], the numeral of a positive [k] at the carrier *)
  add : Big_natural.t -> Big_natural.t -> thm;  (** [⊢ C(a) + C(b) = C(a + b)] *)
  multiply : Big_natural.t -> Big_natural.t -> thm;  (** [⊢ C(a) ⋅ C(b) = C(a b)] *)
  add_congruence : thm -> thm -> thm;  (** [⊢ x + y = x' + y'] from [⊢ x = x'] and [⊢ y = y'] *)
  multiply_congruence : thm -> thm -> thm;  (** likewise for [⋅] *)
  multiply_zero : term -> thm;  (** [⊢ x ⋅ 0 = 0] *)
  zero_add : term -> thm;  (** [⊢ 0 + x = x] *)
}
(** The numeral arithmetic of one carrier, as an engine proves it. *)

val residue : arithmetic -> modulus:Big_natural.t -> vanishing:thm -> Big_natural.t -> thm * Big_natural.t
(** [residue arithmetic ~modulus:m ~vanishing c], for [c ≥ m] and
    [vanishing] the theorem [⊢ C(m) = 0], is [⊢ C(c) = C(r)] with [r] the
    remainder of [c] by [m], or [⊢ C(c) = 0] when [r] is zero, and [r]:
    [C(c) = C(q m) + C(r) = C(q) ⋅ C(m) + C(r) = C(q) ⋅ 0 + C(r) = C(r)].
    @raise Invalid_argument when [c < m]. *)
