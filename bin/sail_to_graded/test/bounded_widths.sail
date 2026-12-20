/* Widths known only at run time, as the ASL's ExtendReg takes the low
   digits of a register, as many as an extension type and a shift allow:
   each word of such a width is held in a word of the signature's width
   that Sail proves at least as wide, with its digits from its own width
   up clear. A generic function called with such a word is translated
   again with its width variable bounded when its own translation reads
   the width, and is called as it stands when it does not. */

enum ExtendType = {ExtendType_SXTB, ExtendType_UXTB, ExtendType_SXTW}

val Extend : forall 'M 'N ('is_unsigned : Bool), ('M >= 0 & 'N >= 0).
  (bits('M), int('N), bool('is_unsigned)) -> bits('N)

function Extend (x, N, is_unsigned) = {
    return(if is_unsigned then {
        assert(constraint(('M >= 0 & 'N >= 'M)));
        ZeroExtend(x, N)
    } else {
        assert(constraint(('M > 0 & 'N >= 'M)));
        SignExtend(x, N)
    })
}

val ExtendReg : forall 'N 'shift,
  'N >= 0 & ('N == 32 | 'N == 64 | not(('shift >= 0 & 'shift <= 4))).
  (bits('N), ExtendType, int('shift), int('N)) -> bits('N)

function ExtendReg (val_name, exttype, shift, N) = {
    assert(shift >= 0 & shift <= 4);
    is_unsigned : bool = undefined;
    len : int = undefined;
    match exttype {
      ExtendType_SXTB => {
          is_unsigned = false;
          len = 8
      },
      ExtendType_UXTB => {
          is_unsigned = true;
          len = 8
      },
      ExtendType_SXTW => {
          is_unsigned = false;
          len = 32
      }
    };
    let is_unsigned = is_unsigned;
    let 'len = min_int(len, N - shift);
    assert(constraint((0 <= 'len - 1 | not(('shift >= 0 & 'shift <= 4)))));
    return(Extend(val_name[len - 1 .. 0] @ Zeros(shift), N, is_unsigned))
}

/* The low digits of a word, as many as a number gives, with the rest
   cleared: the conjunction of two such words and the comparison keep the
   digits above the width clear as they stand, and the negation is made to
   clear them. */

val LowDigits : forall 'n, 1 <= 'n & 'n <= 64. (bits(64), int('n)) -> bits(64)

function LowDigits (x, n) = {
    let low : bits('n) = x['n - 1 .. 0];
    let both = low & not_vec(low);
    if both == Zeros(n) then ZeroExtend(not_vec(low), 64) else ZeroExtend(low, 64)
}

/* The value of the low digits of a word, as many as a local gives, as the
   ASL's AArch32_WatchpointByteMatch selects a byte by them: the digits
   are held in a word of the signature's width with the rest clear, so
   that the held word's value is theirs. */

val ByteSelected : (bits(1), bits(64), bits(8)) -> bool

function ByteSelected (half, vaddress, bas) = {
    bottom : {2, 3} = if half == 0b1 then 2 else 3;
    let 'bottom = bottom in
    [bas[UInt(vaddress[bottom - 1 .. 0])]] != 0b0
}

/* A checked signature constraint supplies a wider capacity than any
   word in the signature or registers. */

val WideBound : forall 'n, 1 <= 'n & 'n <= 4096. (bits(64), int('n)) -> bits(64)

function WideBound (x, n) = {
    let wide : bits('n) = Zeros(n);
    ZeroExtend(x, 128)[63 .. 0]
}

function ReadByte (x : bits(8)) -> bool = x == 0x55

/* The guard proves the effective width is eight at the call. The caller
   still holds the word at its general capacity. */
val ReadHeldByte : forall 'n, 1 <= 'n & 'n <= 64. (bits(64), int('n)) -> bool
function ReadHeldByte (x, n) = {
    let low : bits('n) = x[n - 1 .. 0];
    if n == 8 then ReadByte(low) else false
}

/* An operation that reads the digits that a word of a width bounded at
   run time leaves clear, as the arithmetic shift right copies the top
   digit of the word holding it, is not translated, and the function is
   left out. */

val ShiftedLow : forall 'n, 1 <= 'n & 'n <= 64. (bits(64), int('n)) -> bits(64)

function ShiftedLow (x, n) = {
    let low : bits('n) = x['n - 1 .. 0];
    ZeroExtend(sail_arith_shiftright(low, 1), 64)
}

/* A caller that names a width variable as its callee does, which Sail
   renames in the callee's instantiation, calls the callee by the callee's
   own variable. */

val ExtendLow : forall 'N 'k, ('N == 32 | 'N == 64) & 1 <= 'k. (bits('N), int('k)) -> bits('N)

function ExtendLow (x, k) = {
    let 'M = min_int(k, 'N);
    Extend(x['M - 1 .. 0], 'N, true)
}

/* A width that a mutable variable gives once it is bound to a type
   variable, as the ASL's AArch64_TTEntryAddress slices the input address
   between bounds computed in its branches. */

val TableEntry : forall 'level, 0 <= 'level & 'level <= 3.
  (int('level), bits(1), bits(2), bits(64), bits(56)) -> bits(56)

function TableEntry (level, d128, skl, ia, tablebase) = {
    let 'granulebits = 12;
    let 'descsizelog2 = if d128 == 0b1 then 4 else 3;
    let 'stride = granulebits - descsizelog2;
    let 'levels = 3 - level;
    msb : int = undefined;
    let 'lsb = levels * stride + granulebits;
    if d128 == 0b1 then {
        msb = lsb + stride * (1 + unsigned(skl)) - 1
    } else {
        msb = lsb + stride - 1
    };
    let 'msb = msb;
    assert(constraint((0 <= 'lsb & 'lsb <= 'msb & 'msb < 64)));
    assert(constraint(56 >= 'msb - 'lsb + 1 + 'descsizelog2));
    let index : bits(56) = sail_zero_extend(ia[msb .. lsb] @ sail_zeros(descsizelog2), 56);
    tablebase | index
}

/* A width that no word of the signature bounds, as the SVE vector length
   that the ASL's V_set and Z_read compute, is held in a word of the
   narrowest register width that Sail proves bounds it: that of the
   vector registers, MAX_VL. A slice at that width keeps the digits from
   the vector length up clear. */

type MAX_VL : Int = 2048

type is_VL('vl : Int) -> Bool = ('vl in {128, 256, 512, 1024, 2048})

type vector_length = {'vl, is_VL('vl). int('vl)}

register ZCR : bits(4)

register _Z : vector(32, bits(MAX_VL))

val CurrentVL : unit -> vector_length

function CurrentVL () = {
    let 'n = unsigned(ZCR);
    if n == 0 then 128 else if n == 1 then 256 else 2048
}

val VSet : forall 'n 'width, 'width in {8, 16, 32, 64, 128}.
  (int('n), int('width), bits('width), bool) -> unit

function VSet (n, width, value_name, sve) = {
    let 'VL = CurrentVL();
    assert(n >= 0 & n <= 31);
    let 'vlen = if sve then VL else 128;
    _Z[n][vlen - 1 .. 0] = sail_zero_extend(value_name, vlen)
}

val ZRead : forall 'n, 0 <= 'n & 'n <= 31. int('n) -> bits(MAX_VL)

function ZRead n = {
    let 'VL = CurrentVL();
    sail_zero_extend(_Z[n][VL - 1 .. 0], 2048)
}

/* Widths that no one width bounds, as in the ASL's DecodeBitMasks: a
   length of at most six digits, held at 6, and an element of 1 << len
   digits, which Sail's type of the shift leaves an integer but which is
   2 ^ len, so at most 64 digits, held at the narrowest register width
   that bounds it. Rotating an element is a call of ROR at its width, and
   the element repeated as many times as fill the result, which Sail
   proves of the width 'esize * div('M, 'esize), is a word of the
   result's width. */

type pc_word = bits(64)
register PC : pc_word

val ROR : forall 'N 'shift, ('N > 0 & 'shift >= 0).
  (bits('N), int('shift)) -> bits('N)

function ROR (x, shift) = {
    if shift == 0 then x else
      let 'm = emod_nat(shift, 'N) in sail_shiftright(x, m) | sail_shiftleft(x, 'N - m)
}

val ElementMasks : forall 'M, 'M >= 0. (bits(6), bits(6), int('M)) -> (bits('M), bits('M))

function ElementMasks (imms, immr, M) = {
    let 'len = unsigned(imms[2 .. 0]);
    assert(constraint('len >= 1 & 'len <= 6));
    let levels : bits(6) = sail_zero_extend(sail_ones(len), 6);
    let 's = unsigned(imms & levels);
    let 'r = unsigned(immr & levels);
    let 'esize = _shl_int(1, len);
    let 'd = unsigned(get_slice_int(len, s - r, 0));
    assert(constraint('esize >= 's + 1 & 'esize >= 'd + 1));
    let welem : bits('esize) = sail_zero_extend(sail_ones(s + 1), esize);
    let telem : bits('esize) = sail_zero_extend(sail_ones(d + 1), esize);
    assert(constraint('esize * div('M, 'esize) == 'M));
    let wmask : bits('M) = replicate_bits(ROR(welem, r), ediv_nat(M, esize));
    let tmask : bits('M) = replicate_bits(telem, ediv_nat(M, esize));
    (wmask, tmask)
}

val runtime_ones : forall 'n, 'n >= 0. int('n) -> bits('n)
function runtime_ones count = sail_ones(count)

val widen_mask : forall 'n 'm, 'm >= 'n. (int('m), bits('n)) -> bits('m)
function widen_mask (width, mask) = sail_zero_extend(mask, width)

/* The intermediate word's width is existential and can be zero. */
function ClearLow(addr : bits(64), grain : range(0, 63)) -> bits(64) = {
    let mask = widen_mask(64, runtime_ones(min_int(grain, 64)));
    and_vec(addr, not_vec(mask))
}

/* The mask is truncated to the width of the sliced operand. */
function TestDigits forall 'n, 1 <= 'n <= 64.
    (value : bits(64), width : int('n), high : int, ones : bool) -> bool = {
    let low : bits('n) = value[width - 1 .. 0];
    if ones then is_ones_subrange(low, high, 0) else is_zero_subrange(low, high, 0)
}

/* A loop index that is a width, as in the ASL's Poly32Mod2, is a width
   bounded at run time, held at the width of the word it indexes. */

val Poly32Mod2 : forall 'N, 'N > 32. (bits('N), bits(32)) -> bits(32)

function Poly32Mod2 (data_in, poly) = {
    data : bits('N) = data_in;
    foreach (i from ('N - 1) to 32 by 1 in dec) {
        if data[i] == bitone then {
            data[i - 1 .. 0] = xor_vec(data[i - 1 .. 0], poly @ sail_zeros(i - 32))
        }
    };
    data[31 .. 0]
}

/* Choosing a dynamically bounded word is the choice that UNKNOWN makes, read
   for as many digits as the width, in the word that holds it
   (unknown_prefix): the request is the same as for a word of any other
   width. */
val BoundedUnknown : (bits(64), int) -> bool
function BoundedUnknown(local, n) = {
    let 'n = n;
    assert(constraint(0 <= 'n & 'n <= 63));
    let chosen : bits('n) = undefined;
    return(local == 0xffffffffffffffff & chosen == Zeros(n))
}

/* A choice at a fixed word width remains supported. */
val FixedUnknown : unit -> bits(64)
function FixedUnknown() = undefined

/* A source-defined wrapper cannot hide a bounded UNKNOWN request. */
val WrappedUnknown : forall 'n, 'n >= 0. int('n) -> bits('n)
function WrappedUnknown(n) = undefined

val BoundedWrappedUnknown : (bits(64), int) -> bool
function BoundedWrappedUnknown(local, n) = {
    let 'n = n;
    assert(constraint(0 <= 'n & 'n <= 63));
    let chosen : bits('n) = WrappedUnknown(n);
    return(local == 0xffffffffffffffff & chosen == Zeros(n))
}

val count_leading_zeros = pure {lean: "BitVec.countLeadingZeros", _: "count_leading_zeros"} :
    forall 'N, 'N >= 1. bits('N) -> {'n, 0 <= 'n <= 'N. atom('n)}

function FixedLeadingZeros(x : bits(64)) -> nat = count_leading_zeros(x)

val LowLeadingZeros : forall 'n, 1 <= 'n & 'n <= 64. (bits(64), int('n)) -> nat

function LowLeadingZeros(x, n) = count_leading_zeros(x[n - 1 .. 0])

function FixedTrailingZeros(x : bits(64)) -> nat = count_trailing_zeros(x)

val LowTrailingZeros : forall 'n, 1 <= 'n & 'n <= 64. (bits(64), int('n)) -> nat

function LowTrailingZeros(x, n) = count_trailing_zeros(x[n - 1 .. 0])

function OptionalTrailingZeros(x : bits(64)) -> option(nat) = Some(count_trailing_zeros(x))

val truncate = pure {lem: "vector_truncate", _: "sail_truncate"} :
    forall 'm 'n, 'm >= 0 & 'm <= 'n. (bits('n), int('m)) -> bits('m)

function TruncateFixed(x : bits(64)) -> bits(8) = truncate(x, 8)

val TruncateRuntime : forall 'n, 0 <= 'n & 'n <= 64. (bits(64), int('n)) -> bits(64)
function TruncateRuntime(x, n) = ZeroExtend(truncate(x, n), 64)

/* The same function can be called with a bounded result alone or with
   both its argument and its result held at runtime widths. */
val SelectHigh : forall 'n 'm, 1 <= 'm & 'm <= 'n. (bits('n), int('m)) -> bits('m)
function SelectHigh (x, m) = x['n - 1 .. 'n - 'm]

val ReadHigh : forall 'n 'm, 1 <= 'm & 'm <= 'n & 'n <= 64.
    (bits(64), int('n), int('m)) -> bits(64)
function ReadHigh (x, n, m) = {
    let window : bits('n) = x[n - 1 .. 0];
    ZeroExtend(SelectHigh(window, m), 64)
}

val ReadHighFixed : forall 'm, 1 <= 'm & 'm <= 64. (bits(64), int('m)) -> bits(64)
function ReadHighFixed (x, m) = ZeroExtend(SelectHigh(x, m), 64)

/* A runtime byte count determines the word inside a tuple. Keep the
   count separate from the word's holding dimension at the call. */
val ByteMask : forall 'n, 1 <= 'n <= 8. int('n) -> (bits(8 * 'n), nat)
function ByteMask(count) = (sail_ones(8 * count), count)

function ReadByteMask(count : range(1, 8)) -> (bits(64), nat) = {
    let 'count = count;
    let (mask, size) = ByteMask(count);
    (sail_zero_extend(mask, 64), size)
}

/* The numeric argument instantiates the callee's width. The vector's
   element type uses an equal local alias that determines its carrier. */
val FirstWordHighBit : forall 'n, 1 <= 'n <= 32. (int('n), vector(2, bits('n))) -> bit
function FirstWordHighBit (count, values) = values[0][count - 1]

function FirstWordHighBitFromAlias(count : range(1, 32), x : bits(32)) -> bit = {
    let 'width = count;
    let piece : bits('width) = x['width - 1 .. 0];
    let values : vector(2, bits('width)) = vector_init(piece);
    FirstWordHighBit(count, values)
}

/* Refining the effective entry width does not narrow its holding vector.
   Both branches must also return the tuple in the same result carrier. */
function TagByte(x : bits(8)) -> (bool, bits(8)) = (true, not_vec(x))
function TagHalfword(x : bits(16)) -> (bool, bits(16)) = (false, not_vec(x))

function TagVectorEntry(width : range(8, 16), x : bits(16)) -> (bool, bits(16)) = {
    let 'width = width;
    let piece : bits('width) = x[width - 1 .. 0];
    let values : vector(2, bits('width)) = vector_init(piece);
    let (tag, entry) : (bool, bits('width)) =
        if width == 8 then TagByte(values[0])
        else if width == 16 then TagHalfword(values[0])
        else (false, Zeros(width));
    (tag, ZeroExtend(entry, 16))
}

/* The replacement has a fixed byte type and the vector keeps its maximum
   holding width across the assignment's branches. */
function WriteRefinedByte(width : range(8, 16), x : bits(16), replacement : bits(8)) -> bits(16) = {
    let 'width = width;
    let piece : bits('width) = x[width - 1 .. 0];
    var values : vector(2, bits('width)) = vector_init(piece);
    if width == 8 then values[0] = replacement;
    ZeroExtend(values[0], 16)
}

val riscv_f16Add = pure {lem: "softfloat_f16_add"} :
    (bits(3), bits(16), bits(16)) -> (bits(5), bits(16))

/* A checked external uses the branch's width, while the local still
   occupies the wider word that holds it across branches. */
function AddRefinedHalf(width : range(16, 32), raw : bits(32)) -> bits(32) = {
    let 'width = width;
    let operand : bits('width) = raw[width - 1 .. 0];
    if width == 16 then {
        let (_, rounded) = riscv_f16Add(0b000, operand, operand);
        sail_zero_extend(rounded, 32)
    } else raw
}

/* A pure fold carries a word at the same holding width on each step. */
function FillRuntimePrefix(count : range(1, 64)) -> bits(64) = {
    let 'count = count;
    var prefix : bits('count) = Zeros(count);
    foreach (i from 0 to (count - 1)) {
        prefix[i] = bitone;
    };
    ZeroExtend(prefix, 64)
}

/* Both indices determine one word's effective width. Its bounded
   instance takes both sizes and uses one holding type. */
val FlipProduct : forall 'n 'm, 1 <= 'n & 1 <= 'm. (implicit('n), implicit('m), bits('n * 'm)) -> bits('n * 'm)
function FlipProduct (rows, columns, value) = not_vec(value)

function FlipRuntimeProduct(rows : range(1, 4), columns : range(1, 4), x : bits(16)) -> bits(16) = {
    let 'rows = rows;
    let 'columns = columns;
    let value : bits('rows * 'columns) = x[rows * columns - 1 .. 0];
    ZeroExtend(FlipProduct(rows, columns, value), 16)
}

/* Carry above the effective width must be cleared before extending. */
function AddRuntimePrefix(count : range(1, 16), x : bits(16), increment : int) -> bits(16) = {
    let 'count = count;
    let prefix : bits('count) = x[count - 1 .. 0];
    ZeroExtend(prefix + increment, 16)
}
