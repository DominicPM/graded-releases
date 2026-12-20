/* An integer with the digits of a window replaced, in two's complement, as
   the prelude's integer_update_subrange does with set_slice_int (Replace). */

val Replace : (int, bits(8)) -> int

function Replace (n, x) = set_slice_int(8, n, 4, x)

val ReplaceAt : forall 'lo, 'lo >= 0. (int, int('lo), bits(4)) -> int

function ReplaceAt (n, lo, x) = set_slice_int(4, n, lo, x)
