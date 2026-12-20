/* A word whose width a guard fixes is resized where a function takes a word
   of that width: under size == 4, the 8 * size bits of the data are the 32 bits
   that Device takes. */

register Log : bits(32)

val Device : bits(32) -> unit

function Device data = Log = data

val Forward : forall 'size, 'size > 0. (int('size), bits(8 * 'size)) -> unit

function Forward (size, data) =
    if size == 4 then Device(data) else ()

/* A match fixes the value of a derived width used only by one arm. */
val FillTail : forall 'n, 'n in {16, 32, 64}. (bits('n), int('n)) -> bits('n)
function FillTail (word, n) =
    match n {
        64 => Ones(n - 52) @ word[51 .. 0],
        _ => word
    }

val ClipSigned : forall 'm 'n, 'n >= 'm & 'm > 1. (int('m), bits('n)) -> bits('m)
function ClipSigned(width, value) = {
    if UInt(value) < UInt(0b0 @ Ones('m - 1)) then {
        Log = 0x00000001;
        0b0 @ Ones('m - 1)
    } else {
        Log = 0x00000000;
        value[width - 1 .. 0]
    }
}
