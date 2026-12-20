/* Variables that only case tells apart, after the logical shifted
   decoders: the encoding's N field beside n = UInt(Rn) is n_field, so
   that no name stands for both. */

val Decode : (bits(5), bits(1)) -> (int, bool)

function Decode (Rn, N) = {
    let n : int = UInt(Rn);
    let invert : bool = N == 0b1;
    (n, invert)
}

/* The matched fields need their own widths. The tests only compare them
   with literals, so the result of the match does not constrain them. */
function BothLowFields(left : bits(4), right : bits(4)) -> bool =
    match (left[1 .. 0], right[1 .. 0]) {
      (a, b) => a == 0b11 & b == 0b11
    }

function SignedLowWord(input : bits(32)) -> int = {
    let low = input[15 .. 0];
    SInt(low)
}
