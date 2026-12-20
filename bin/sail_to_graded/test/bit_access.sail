/* Single digits of a word: a digit read compared with a one-bit literal, a
   digit written with Bit(0b1) in a mutable copy, and Ones. A Sail bit is a
   one-bit word, so a read is a one-digit slice, a write replaces a field,
   and Ones is -1. */

val CounterMask : (bits(32), int, bool) -> bits(32)

function CounterMask (enabled, index, cycles) = {
    assert(0 <= index & index < 31);
    var mask : bits(32) = enabled;
    if cycles then {
        mask[31] = Bit(0b1)
    };
    mask[index] = Bit(0b0);
    return(mask)
}

val IsNegative : bits(64) -> bool

function IsNegative x = [x[63]] == 0b1

val AllOnes : bits(16) -> bool

function AllOnes x = x == Ones(16)

/* Carry values are Sail bits and may be rewrapped as one-digit words. */
val CarryWord : (bits(8), bool) -> bits(1)
function CarryWord (x, enabled) = {
    let carry_out = if enabled then x[0] else bitzero;
    [carry_out]
}

val RewrapBit : bit -> bits(1)
function RewrapBit bit = [bit]

/* The exclusive or of two digits, written as a digit, is their inequality. */
val ParityDigit : (bits(8), bits(8)) -> bits(8)
function ParityDigit (x, y) = {
    var z : bits(8) = x;
    z[0] = Bit(xor_vec(x[1 .. 1], y[2 .. 2]));
    return(z)
}
