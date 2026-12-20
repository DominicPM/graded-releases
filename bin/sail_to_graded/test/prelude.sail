/* The Sail library and the few ASL primitives that the golden fragments use.

   The includes are those of the sail-arm prelude; definitions from Sail's
   own library are left out of the translation. The ASL primitives are
   declared as externs, as sail-arm declares them, so that they contribute
   nothing to the output beyond the calls in each fragment. */

default Order dec

$include <smt.sail>
$include <flow.sail>
$include <arith.sail>
$include <vector_dec.sail>
$include <string.sail>
$include <option.sail>
$include <mono_rewrites.sail>
$include <reverse_endianness.sail>

val eq_any = pure {lem: "eq", coq: "generic_eq", lean: "BEq.beq", _: "eq_anything"} : forall ('a : Type). ('a, 'a) -> bool

overload operator == = {eq_any}

val neq_any = pure {lem: "neq", coq: "generic_neq", lean: "bne", _: "neq_anything"} : forall ('a : Type). ('a, 'a) -> bool

overload operator != = {neq_any}

val UInt =pure {lean: "BitVec.toNat", _: "uint"} : forall 'n. bits('n) -> {'m, 0 <= 'm < 2 ^ 'n. int('m)}

val SInt = pure {lean: "BitVec.toInt", _: "sint"} : forall 'n, 'n > 0. bits('n) -> {'m, - (2 ^ ('n - 1)) <= 'm < 2 ^ ('n - 1). int('m)}

val Zeros = pure "zeros" : forall 'n, 'n >= 0. implicit('n) -> bits('n)

val Ones = pure "ones" : forall 'n, 'n >= 0. implicit('n) -> bits('n)

val IsZero = pure "is_zero" : forall 'n, 'n >= 0. bits('n) -> bool

val ZeroExtend = pure "zero_extend" : forall 'n 'm, 'n >= 0 & 'm >= 'n. (bits('n), int('m)) -> bits('m)

val SignExtend = pure "sign_extend" : forall 'n 'm, 'n > 0 & 'm >= 'n. (bits('n), int('m)) -> bits('m)

val Bit = pure "bit_of_bits" : bits(1) -> bit

val integer_subrange = pure "integer_subrange" : forall 'hi 'lo, 'lo <= 'hi. (int, int('hi), int('lo)) -> bits('hi - 'lo + 1)

overload vector_subrange = {integer_subrange}

val ediv_nat = pure {lean: "Int.ediv", _: "quotient"} : forall 'n 'm, 'n >= 0 & 'm > 0. (int('n), int('m)) -> int(div('n, 'm))

val emod_nat = pure {lean: "Nat.mod", _: "modulus"} : forall 'n 'm, 'n >= 0 & 'm > 0. (int('n), int('m)) -> int(mod('n, 'm))
