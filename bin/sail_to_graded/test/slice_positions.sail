/* Slices at positions that Sail does not constrain, which Sail's libraries
   for theorem provers read through the natural part of the integer: the
   granule that DecodeGPTGranules takes at an unbounded index, and one at a
   position that may be negative. */

val GPTGranule : (bits(64), int) -> bits(4)

function GPTGranule(entry, index) = slice(entry, index * 4, 4)

val ByteBelow : (bits(64), int) -> bits(8)

function ByteBelow(w, n) = slice(w, n - 8, 8)

/* The result width of a slice does not determine its input's width. */
function SliceExtended(x : bits(8)) -> bits(4) = slice(ZeroExtend(x, 16), 6, 4)

function IntByte(i : int, start : int) -> bits(8) = get_slice_int(8, i, start)

function IntRange(i : int, start : int) -> bits(8) = {
  let 'start = start;
  integer_subrange(i, start + 7, start)
}

val IntWindow : forall 'hi 'lo, 'lo <= 'hi. (int, int('hi), int('lo)) -> bits('hi - 'lo + 1)
function IntWindow(i, hi, lo) = get_slice_int(hi - lo + 1, i, lo)
