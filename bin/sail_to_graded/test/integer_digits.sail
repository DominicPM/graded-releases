/* Digits of integers and positions computed from integers, as the ASL
   prelude's Slice_int and integer_access take them, and functions whose
   only parameter is an ascribed (). */

val Slice_int : forall 'w, 'w >= 0. (int, int, int('w)) -> bits('w)

function Slice_int(i, l, n) = get_slice_int(n, i, l)

val integer_access : forall 'n. (int, int('n)) -> bit

function integer_access(i, n) = (integer_subrange(i, n, n))[0]

/* An address rounded down to a multiple of an alignment, as Align_bits
   rounds it. */
val AlignDown : (bits(16), int) -> bits(16)

function AlignDown(x, y) = Slice_int(fdiv_int(UInt(x), y) * y, 0, 16)

/* The halfword of a doubleword that the remainder of an index by four
   selects, as mapvpmw selects it. */
val Lane : (bits(64), int) -> bits(16)

function Lane(w, index) = {
  let lsb = fmod_int(index, 4) * 16;
  slice(w, lsb, 16)
}

/* The sign digit of a doubleword's integer. */
val SignDigit : int -> bit

function SignDigit(i) = integer_access(i, 63)

/* Comparing digits sliced from signed integers requires a fixed carrier. */
val CarryChanged : (bits(64), int) -> bool

function CarryChanged(word, increment) = {
  let 'old = UInt(word);
  let 'new_value = old + increment;
  [Slice_int(old, 64, 1)[0]] != [Slice_int(new_value, 64, 1)[0]]
}

/* An unspecified truth value, from a function whose only parameter is
   (), with its type written in the clause. */
val UnknownFlag : unit -> bool

function UnknownFlag() : unit -> bool = undefined
