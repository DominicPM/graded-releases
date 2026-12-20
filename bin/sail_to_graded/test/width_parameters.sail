/* Width parameters: an integer parameter whose value is a width that only
   the body's types use, as the move-wide execute function's datasize
   types its result, with the values 32 and 64 its constraints allow; a
   width that only the type of a mutable variable's value uses, as in the
   conditional-select execute function, where the width of the call that
   gives its value is fixed by an ascription; a width that no parameter
   has, which is the width of a word variable once one is bound; and a
   length between one and eight, whose constraints give a range rather
   than a list of values and whose signature has no type variable for it:
   its word is held in a word of eight digits, the width of the signature
   that Sail proves at least as wide, with the digits from the length up
   clear. */

val MoveWide : forall 'datasize, 'datasize == 32 | 'datasize == 64. (int('datasize), bits(16)) -> bits(64)

function MoveWide (datasize, imm) = {
    let result : bits('datasize) = ZeroExtend(imm, datasize);
    ZeroExtend(result, 64)
}

val MoveWide64 : bits(16) -> bits(64)

function MoveWide64 imm = MoveWide(64, imm)

val Filled : forall 'width, 'width == 32 | 'width == 64. int('width) -> bits('width)

function Filled width = Ones(width)

val Select : forall 'datasize, 'datasize == 32 | 'datasize == 64. (int('datasize), bool) -> bits(64)

function Select (datasize, invert) = {
    result : bits('datasize) = Filled(datasize);
    if invert then {
        result = not_vec(result)
    };
    ZeroExtend(result, 64)
}

val Clipped : forall 'N, 'N > 0. (int, int('N)) -> bits('N)

function Clipped (amount, N) = {
    let result : bits('N) = sail_zeros(N);
    if amount < N then result else not_vec(result)
}

val LowDigits : forall 'n, 1 <= 'n & 'n <= 8. (bits(8), int('n)) -> bits(8)

function LowDigits (x, n) = {
    let low : bits('n) = x['n - 1 .. 0];
    ZeroExtend(low, 8)
}

/* A single width fixed by the signature determines its half and the
   width of a slice in the body. */
val FixedHalf : forall 'n, 'n == 32. (bits('n), bits(div('n, 2)), int('n)) -> bits('n)
function FixedHalf(value, half, width) = {
    let upper : bits('n - 1) = value[width - 1 .. 1];
    xor_vec(ZeroExtend(upper, width), ZeroExtend(half, width))
}

function UseFixedHalf(value : bits(32), half : bits(16)) -> bits(32) =
    FixedHalf(value, half, 32)

/* The signature fixes an integer used as a width only in the body. */
val LocalHalf : forall 'n, 'n == 32. (bits(64), int('n)) -> bits(64)
function LocalHalf (value, width) = {
    let lower : bits(div('n, 2)) = value[ediv_nat(width, 2) - 1 .. 0];
    ZeroExtend(lower, 64)
}

/* The existential size occurs only in the slice consumed by extension. */
val ExtendedSlice : forall 'n, 1 <= 'n & 'n <= 8. (bits(8), int('n)) -> bits(16)
function ExtendedSlice (value, count) =
    ZeroExtend(value[min_int(count, 4) - 1 .. 0], 16)

val FillHigh : forall 'n, 'n >= 0. implicit('n) -> bits('n)
function FillHigh(count) = sail_ones(count)

val BoxWord : forall 'n 'm, 0 < 'n & 'n <= 'm. (implicit('m), bits('n)) -> bits('m)
function BoxWord(width, value) = FillHigh('m - 'n) @ value

function BoxFull(value : bits(64)) -> bits(64) = BoxWord(8 * 8, value)
function BoxHalf(value : bits(32)) -> bits(64) = BoxWord(value)

val ReadMask : forall 'n, 0 < 'n & 'n <= 8. (bits(8), int('n), bool) -> bits('n)
function ReadMask(value, count, unmasked) =
    if unmasked then FillHigh(count) else FillHigh('n - count) @ value[count - 1 .. 0]
