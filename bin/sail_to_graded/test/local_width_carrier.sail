/* A bounded local word can hold a source-dependent width even when the
   function has neither a word parameter nor a direct word register. */
val GetCount : unit -> int
function GetCount() = 10

val ClearLocal : unit -> bool
function ClearLocal() = {
  let 'n = GetCount();
  w : bits(64) = 0xffffffffffffffff;
  if n < 31 then {
    assert(constraint(0 <= 'n & 'n <= 30));
    w[30 .. n] = Zeros(31 - n)
  };
  return(w == 0xffffffffffffffff)
}

/* An unbounded local word keeps its size as a value. */
val UnboundedLocal : int -> bool
function UnboundedLocal(n) = {
  let 'width = n;
  assert(constraint(0 <= 'width));
  let fixed : bits(64) = 0xffffffffffffffff;
  let wide : bits('width) = Zeros(width);
  return(fixed == 0xffffffffffffffff & wide == Zeros(width))
}

/* A width may be nonnegative even when one of its components is negative. */
val SignedWidthComponent : (bits(64), int) -> bool
function SignedWidthComponent(local, n) = {
  let 'n = n;
  assert(constraint(-2 <= 'n & 'n <= 1));
  let w : bits(3 + 'n) = Ones(3 + n);
  return(local == 0xffffffffffffffff & unsigned(w) == 3)
}

/* A nonnegative width can contain a negative intermediate difference. */
val NestedWidthDifference : (bits(64), int) -> bool
function NestedWidthDifference(local, n) = {
  let 'n = n;
  assert(constraint(1 <= 'n & 'n <= 2));
  let w : bits(3 + (1 - 'n * 'n)) = Ones(3 + (1 - n * n));
  return(local == 0xffffffffffffffff & unsigned(w) == 0)
}

/* The same signed component can come directly from a signature index. */
val SignedSignatureWidth : forall 'n, -2 <= 'n & 'n <= 1. (bits(64), int('n)) -> bool
function SignedSignatureWidth(local, n) = {
  let w : bits(3 + 'n) = Ones(3 + n);
  return(local == 0xffffffffffffffff & unsigned(w) == 3)
}

/* Finite negative signature indices are kept signed in each split branch. */
val FiniteSignedWidth : forall 'n, 'n in {-1, 0}. (bits(64), int('n)) -> bool
function FiniteSignedWidth(local, n) = {
  let w : bits(3 + 'n) = Ones(3 + n);
  return(local == 0xffffffffffffffff & unsigned(w) == 3)
}

/* Sail introduces an index for the checked range of discarded digits. */
function ExtendLowSigned(source : bits(64), discarded : {0, 7, 16}) -> bits(64) =
  SignExtend(source[63 - discarded .. 0], 64)

let trim_width : range(0, 8) = 5

function WindowMask(source : bits(64)) -> bits(64) =
  source & ZeroExtend(Ones(trim_width), 64)

/* A bounded natural exponent bounds a derived width without a fixed
   word in the signature or body. */
function BytePrefix(count_exp : range(0, 5)) -> nat = {
  let 'count_exp = count_exp;
  let w : bits(8 * 2 ^ 'count_exp) = Ones(8 * (2 ^ count_exp));
  UInt(w)
}

function ReadUnknownPrefix(n : nat) -> nat = {
  let 'n = n;
  let value : bits('n) = undefined;
  UInt(value)
}

function LowRuntimeByte(n : nat) -> bits(8) = {
  let 'n = n;
  assert(n >= 8);
  let value : bits('n) = undefined;
  value[7 .. 0]
}

function WidenRuntimeByte(n : nat, value : bits(8)) -> nat = {
  let 'n = n;
  assert(n >= 8);
  UInt(ZeroExtend(value, n))
}

function UpdateRuntimeByte(n : nat, replacement : bits(8)) -> bits(8) = {
  let 'n = n;
  assert(n >= 8);
  var buffer : bits('n) = undefined;
  buffer[7 .. 0] = replacement;
  buffer[7 .. 0]
}

function RepeatAndReverseBytes(n : nat, value : bits(16)) -> nat = {
  let 'n = n;
  assert(n > 0);
  let repeated : bits(16 * 'n) = replicate_bits(value, n);
  let combined : bits(16 * 'n + 16) = value @ repeated;
  assert(constraint(16 * 'n + 16 in {32, 64, 128}));
  UInt(reverse_endianness(combined))
}

/* Fixed-width concatenation shares this theory with runtime bitvectors. */
function JoinBytes(high : bits(8), low : bits(8)) -> bits(16) = high @ low

val TaggedMask : forall 'width, 'width >= 2. (bits(1), int('width)) -> (bool, bits('width))
function TaggedMask(high, width) = {
  let result : bits('width) = high @ Ones(width - 1);
  (true, result)
}

function ShiftRuntimeWords(n : nat, count : int) -> nat = {
  let 'n = n;
  assert(n > 0);
  let a : bits('n) = undefined;
  let b : bits('n) = undefined;
  UInt(add_bits(sail_shiftleft(a, count), or_vec(and_vec(a, not_vec(b)), sail_shiftright(b, count))))
}

val SliceInteger : forall 'hi 'lo, 'lo <= 'hi. (int, int('hi), int('lo)) -> bits('hi - 'lo + 1)
function SliceInteger(value, high, low) = get_slice_int(high - low + 1, value, low)

function ReadRuntimeIntegerSlice(high : nat, value : int) -> nat = {
  let 'high = high;
  let digits : bits('high + 1) = SliceInteger(value, high, 0);
  UInt(digits)
}

function CompareSignedWidths(n : nat, fixed_word : bits(8)) -> bool = {
  let 'n = n;
  assert(n > 0);
  let runtime_word : bits('n) = undefined;
  SInt(runtime_word) < SInt(fixed_word)
}
