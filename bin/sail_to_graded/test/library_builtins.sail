/* Sail library functions that the memory path calls: the mono-rewrites'
   tests of subranges, the reversal of a word's bytes, the test of an
   option, the update of a slice, and digits of integers read as one-digit
   words. */

val integer_access : forall 'n. (int, int('n)) -> bit

function integer_access(i, n) = (integer_subrange(i, n, n))[0]

/* A test of the digits above a position, as AbovePPS makes it. */
val AboveClear : (bits(56), range(0, 55)) -> bool

function AboveClear(address, pps) = is_zero_subrange(address, 55, pps)

/* A test of digits between positions that may cross, as
   DecodeGPTTableEntry makes it. */
val BetweenClear : (bits(64), int) -> bool

function BetweenClear(entry, top) = is_zero_subrange(entry, top - 2, 12)

/* A test that a field of literal positions is set. */
val FieldSet : bits(64) -> bool

function FieldSet(w) = is_ones_subrange(w, 63, 48)

val Swap : bits(32) -> bits(32)

function Swap(w) = reverse_endianness(w)

val Pending : option(bits(8)) -> bool

function Pending(o) = is_some(o)

/* The update of a field at a literal position, as the system register
   writes make it with SetSlice. */
val SetField : (bits(64), bits(8)) -> bits(64)

function SetField(w, v) = set_slice_bits(64, 8, w, 24, v)

/* The digits of an integer read as one-digit words, as
   IncrementInstructionCounter and EncodeGPCSC read them. */
val Carry : (int, int) -> bool

function Carry(old_value, new_value) = [integer_access(old_value, 64)] != [integer_access(new_value, 64)]

val LevelCode : int -> bits(6)

function LevelCode(level) = 0b00000 @ [integer_access(level, 0)]

function AbsentOption forall ('a : Type). (value : option('a)) -> bool = is_none(value)

function MaskDown(value : bits(16)) -> bits(8) = sail_mask(8, value)

function MaskUp(value : bits(8)) -> bits(16) = sail_mask(16, value)

/* Sail elaborates the Boolean input to a quantified singleton. Its
   Graded correspondence still accepts an ordinary Boolean value. */
val riscv_f16roundToInt = pure {lem: "softfloat_f16_round_to_int"} :
    (bits(3), bits(16), bool) -> (bits(5), bits(16))

function RoundHalf(value : bits(16), exact : bool) -> (bits(5), bits(16)) =
    riscv_f16roundToInt(0b000, value, exact)

function IsAbsentHalf(value : option(bits(16))) -> bool = value == None()
