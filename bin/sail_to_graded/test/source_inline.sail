/* A defined pure helper cannot be translated at its unconstrained lower
   bound, but a checked call can provide a suitable bound. */
register Side : int

val Advance : int -> int
function Advance i = { Side = i; i }

val ModelSlice : forall 'hi 'lo, 'lo <= 'hi. (int, int('hi), int('lo)) -> bits('hi - 'lo + 1)
function ModelSlice (i, hi, lo) = not_vec(get_slice_int(hi - lo + 1, i, lo))

val Caller : int -> bits(8)
function Caller i = ModelSlice(i, 7, 0)

val Offset : int -> bits(8)
function Offset i = ModelSlice(i, 8, 1)

val EffectCaller : int -> bits(8)
function EffectCaller i = {
  let selected = Advance(i);
  ModelSlice(selected, 7, 0)
}

register Entries : vector(2, int)
register Encoded : bits(8)

/* Rechecking a source call retains the vector entry already evaluated
   by the surrounding computation. */
function StoreEntry (index : {0, 1}) -> unit = {
  Encoded = ModelSlice(Entries[index], 7, 0)
}

/* A negative lower bound is valid Sail input, so it must not acquire the
   zero-bound specialization. */
val Negative : int -> bits(8)
function Negative i = ModelSlice(i, 6, -1)

/* Inlining may not duplicate a computed argument. */
val ModelDuplicate : forall 'hi 'lo, 'lo <= 'hi. (int, int('hi), int('lo)) -> bits('hi - 'lo + 1)
function ModelDuplicate (i, hi, lo) = get_slice_int(hi - lo + 1, i + i, lo)

val DuplicateCaller : int -> bits(8)
function DuplicateCaller i = ModelDuplicate(i + 1, 7, 0)

/* A source free variable must not be captured by the caller's scope. */
let bias : int = 3
val ModelGlobal : forall 'hi 'lo, 'lo <= 'hi. (int, int('hi), int('lo)) -> bits('hi - 'lo + 1)
function ModelGlobal (i, hi, lo) = get_slice_int(hi - lo + 1, i + bias, lo)
val GlobalCaller : int -> bits(8)
function GlobalCaller i = {
  let bias = 9;
  ModelGlobal(i, 7, 0)
}

/* Type parameters unused in explicit syntax can be rechecked at the call. */
val ModelPoly : forall ('a : Type) 'hi 'lo, 'lo <= 'hi. (int, int('hi), int('lo), 'a) -> bits('hi - 'lo + 1)
function ModelPoly (i, hi, lo, witness) = get_slice_int(hi - lo + 1, i, lo)
val PolyCaller : (int, bool) -> bits(8)
function PolyCaller (i, witness) = ModelPoly(i, 7, 0, witness)

/* Inlining does not authorize an unapproved external inside the source body. */
val Vendor = pure { lem: "vendor_integer", _: "vendor_integer" } : int -> int
val ModelExternal : forall 'hi 'lo, 'lo <= 'hi. (int, int('hi), int('lo)) -> bits('hi - 'lo + 1)
function ModelExternal (i, hi, lo) = get_slice_int(hi - lo + 1, Vendor(i), lo)
val ExternalCaller : int -> bits(8)
function ExternalCaller i = ModelExternal(i, 7, 0)

/* A second source helper must retain the first helper's actual body. */
val ModelNested : forall 'hi 'lo, 'lo <= 'hi. (int, int('hi), int('lo)) -> bits('hi - 'lo + 1)
function ModelNested (i, hi, lo) = ModelSlice(i, hi, lo)
val NestedCaller : int -> bits(8)
function NestedCaller i = ModelNested(i, 7, 0)
val NestedNegative : int -> bits(8)
function NestedNegative i = ModelNested(i, 6, -1)
val ModelNestedExternal : forall 'hi 'lo, 'lo <= 'hi. (int, int('hi), int('lo)) -> bits('hi - 'lo + 1)
function ModelNestedExternal (i, hi, lo) = ModelExternal(i, hi, lo)
val NestedExternalCaller : int -> bits(8)
function NestedExternalCaller i = ModelNestedExternal(i, 7, 0)

/* A total width of an already-evaluated word may accompany a computed
   argument in a nested specialized source call. */
val WidthSlice : forall 'n, 'n >= 0. (int, int, int('n)) -> bits('n)
function WidthSlice (i, low, n) = get_slice_int(n, i, low)
val WidthCaller : forall 'n, 'n >= 0. (bits('n), int) -> bits('n)
function WidthCaller (x, i) = WidthSlice(i + 1, 0, sizeof('n))

/* Explicit type variables must not be captured from the caller environment. */
val ModelTyped : forall ('a : Type). 'a -> 'a
function ModelTyped x = (x : 'a)
val TypedCaller : bool -> bool
function TypedCaller x = ModelTyped(x)

/* Preserve an explicitly defined polymorphic body instead of replacing its
   name with a primitive equality test. */
val PolyOverride : forall ('a : Type). ('a, 'a) -> bool
function PolyOverride (x, y) = true
val PolyOverrideCaller : (bits(8), bits(8)) -> bool
function PolyOverrideCaller (x, y) = PolyOverride(x, y)
val PolyComputed : (bits(8), bits(8)) -> bool
function PolyComputed (x, y) = PolyOverride(not_vec(x), y)

/* Checked unsigned conversion of an already evaluated word is total;
   the other numeric argument may still require computation. */
val UInt0 = pure { lem: "uint", _: "uint" } : forall 'n. bits('n) -> {'m, 0 <= 'm < 2 ^ 'n. int('m)}
val UnsignedCaller : (bits(8), int) -> bits(8)
function UnsignedCaller (word, n) = {
  assert(n == 8);
  ModelSlice(UInt0(word), n - 1, 0)
}

/* A derived result width can use the carrier picked by the caller. */
val BoundedCaller : forall 'n, 1 <= 'n & 'n <= 8. (int, int('n)) -> bits(8)
function BoundedCaller (i, n) = ZeroExtend(ModelSlice(i, n - 1, 0), 8)

/* Specializing the full-width call erases an empty pad. The nonempty
   case retains the original all-ones extension. */
val PadOnes : forall 'n 'm, 'n <= 'm. (implicit('m), bits('n)) -> bits('m)
function PadOnes (size, x) = Ones('m - 'n) @ x

val FullWidthPad : bits(8) -> bits(8)
function FullWidthPad x = PadOnes(mult_atom(2, 4), x[7 .. 0])

val NarrowPad : bits(4) -> bits(8)
function NarrowPad x = PadOnes(mult_atom(2, 4), x[3 .. 0])

/* Sign extension fixes only the result width. Keep the width of the slice
   in the value that is bound to the local. */
val ExtendSignedWord : forall 'n 'm, 0 < 'n & 'n <= 'm. (implicit('m), bool, bits('n)) -> bits('m)
function ExtendSignedWord (size, use_sign, word) = if use_sign then SignExtend(word, size) else ZeroExtend(word, size)

function ExtendSignedSlice(use_sign : bool, x : bits(32)) -> bits(32) = {
  let digits = x[15 .. 0];
  ExtendSignedWord(32, use_sign, digits)
}

/* The pure unused size calculation must not leave an ambiguous Graded
   arithmetic term before a computation that can return early. */
function ReturnWithoutSize(stop : bool, exponent : nat) -> int = {
  let unused = 2 ^ exponent;
  if stop then return(0);
  Side = 1;
  1
}

/* An inlined concatenation must place its pieces in the carrier of the
   checked call. Otherwise the shift can discard the high piece. */
val JoinParts : forall 'n, 'n > 0. (bits('n), bits('n)) -> bits(2 * 'n)
function JoinParts (high, low) = high @ low

function JoinRefinedParts(n : range(1, 8), input : bits(8)) -> bits(16) = {
  let 'width = n;
  let part : bits('width) = sail_mask(n, input);
  assert(n == 8);
  (JoinParts(part, part) : bits(16))
}
