/* Integer operations: shifts by natural amounts and by amounts that may
   be negative, of integers and of words, powers of two, and floored
   division and remainder, as Arm's pseudocode uses them. A computed
   integer that is returned at once is an integer, as asl_Int's natural
   branch is, and a variable of a set of naturals is a natural, as REV's
   container size is. */

val ElementSize : bits(2) -> int

function ElementSize size = shl_int(8, UInt(size))

val Lanes : bits(2) -> int

function Lanes size = shl_int(1, UInt(size))

function ElementCode(size : bits(2), flag : bool) -> int = {
    let element_size = shl_int(8, UInt(size));
    if flag then match element_size { 8 => 1, 16 => 2, _ => 0 }
    else match element_size { 32 => 3, 64 => 4, _ => 0 }
}

val AlignDown : (int, int) -> int

function AlignDown (x, y) = fdiv_int(x, y) * y

val Offset : (nat, nat) -> int

function Offset (x, y) = fmod_int(x, y)

val Wrap : (int, int) -> int

function Wrap (x, y) = fmod_int(x, y)

val Half : int -> int

function Half x = shr_int(x, 1)

val Range : nat -> int

function Range n = pow2(n) - 1

val Field : bits(32) -> bits(4)

function Field x = slice(x, 8, 4)

val Repeat : bits(8) -> bits(32)

function Repeat x = replicate_bits(x, 4)

val Low : int -> bits(8)

function Low i = get_slice_int(8, i, 0)

val Middle : int -> bits(8)

function Middle i = get_slice_int(8, i, 4)

val Bytes : nat -> int

function Bytes x = ediv_nat(x, 8) + emod_nat(x, 8)

val Distance : (int, int) -> int

function Distance (x, y) = abs_int_plain(x - y)

val Smaller : (int, int) -> int

function Smaller (x, y) = min_int(x, y)

val Larger : (int, int) -> int

function Larger (x, y) = max_int(x, y)

val Scale : (int, int) -> int

function Scale (x, n) = _shl_int_general(x, n)

val ShiftWord : (bits(8), int) -> bits(8)

function ShiftWord (x, n) = sail_shiftleft(x, n)

val Position : bits(2) -> int

function Position hw = UInt(hw @ 0b0000)

val SameSign : (int, int) -> bool

function SameSign (x, y) = (x < 0) == (y < 0)

val asl_Int : forall 'N 'is_unsigned, 'N >= 0.
  (bits('N), bool('is_unsigned)) -> int

function asl_Int (x, is_unsigned) = {
    let 'result = if is_unsigned then UInt(x) else {
        assert(constraint('N > 0));
        SInt(x)
    };
    return(result)
}

register Size : bits(8)

val Containers : forall 'size, 'size in {16, 32, 64}. int('size) -> unit

function Containers size = {
    Size = get_slice_int(8, size, 0)
}

val ContainerSize : bits(2) -> unit

function ContainerSize opc = {
    size : {16, 32, 64} = 16;
    match opc {
      0b00 => {
          Size = 0xFF
      },
      0b01 => {
          size = 16
      },
      0b10 => {
          size = 32
      },
      0b11 => {
          size = 64
      }
    };
    let 'size = size;
    Containers(size)
}

/* Exponents at and above the host integer boundary stay exact. */
val PowerSixtyOne : unit -> int
function PowerSixtyOne () = pow2(61)

val PowerSixtyTwo : unit -> int
function PowerSixtyTwo () = pow2(62)

val PowerSixtyThree : unit -> int
function PowerSixtyThree () = pow2(63)

/* RISC-V's declared primitive names retain their reviewed signatures. */
val sub_vec = pure {c: "sub_bits", cpp: "sub_bits", lean: "_lean_sub", _: "sub_vec"} :
    forall 'n. (bits('n), bits('n)) -> bits('n)
val quot_positive_round_zero = pure {lem: "hardware_quot", lean: "Int.tdiv", rocq: "Z.quot", _: "tdiv_int"} :
    forall 'n 'm, 'n >= 0 & 'm > 0. (int('n), int('m)) -> int(div('n, 'm))
function ModelSubtract(x : bits(8), y : bits(8)) -> bits(8) = sub_vec(x, y)
function PositiveQuotient(n : nat) -> nat = quot_positive_round_zero(n, 3)
let vector_bytes : int = quot_positive_round_zero(256, 8)

val rem_positive_round_zero = pure {lem: "hardware_mod", lean: "Int.tmod", rocq: "Z.rem", _: "tmod_int"} :
    forall 'n 'm, 'n >= 0 & 'm > 0. (int('n), int('m)) -> int(mod('n, 'm))
function PositiveRemainder(n : nat) -> nat = rem_positive_round_zero(n, 3)
let remaining_bits : int = rem_positive_round_zero(257, 8)

val quot_round_zero = pure {lem: "hardware_quot", lean: "Int.tdiv", rocq: "Z.quot", _: "tdiv_int"} :
    forall 'm, 'm != 0. (int, int('m)) -> int
val rem_round_zero = pure {lem: "hardware_mod", lean: "Int.tmod", rocq: "Z.rem", _: "tmod_int"} :
    forall 'm, 'm != 0. (int, int('m)) -> int
function SignedQuotient(n : int) -> int = quot_round_zero(n, -3)
function SignedRemainder(n : int) -> int = rem_round_zero(n, -3)

function CompareNumerals() -> bool = 7 <= 8

val sub_vec_int = pure {c: "sub_bits_int", cpp: "sub_bits_int", lean: "BitVec.subInt", _: "sub_vec_int"} :
    forall 'n. (bits('n), int) -> bits('n)
function ModelSubtractInteger(x : bits(8), i : int) -> bits(8) = sub_vec_int(x, i)

val "shift_bits_left" : forall 'n 'm. (bits('n), bits('m)) -> bits('n)
val "shift_bits_right" : forall 'n 'm. (bits('n), bits('m)) -> bits('n)
function ModelShiftLeft(x : bits(8), count : bits(4)) -> bits(8) = shift_bits_left(x, count)
function ModelShiftRight(x : bits(8), count : bits(4)) -> bits(8) = shift_bits_right(x, count)
