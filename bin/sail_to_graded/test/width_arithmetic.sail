/* Widths that are sums and products of width variables, as the ASL writes
   the double-width results of its multiplies and the concatenation of two
   operands: the sum or product of their types in the dimension class, and
   a resize at a call that writes the width otherwise. */

val Join : forall 'm 'n, 'm > 0 & 'n > 0. (bits('m), bits('n)) -> bits('m + 'n)

function Join (high, low) = high @ low

val Double : forall 'esize, 'esize > 0. bits('esize) -> bits(2 * 'esize)

function Double x = x @ x

val Widen : forall 'n, 'n > 0. bits('n) -> bits(2 * 'n)

function Widen x = Double(x)

val DoubleByte : bits(8) -> bits(16)

function DoubleByte b = Double(b)

val Low : forall 'esize, 'esize > 0. (int('esize), bits(2 * 'esize)) -> bits('esize)

function Low (esize, x) = x[esize - 1 .. 0]

val LowByte : bits(16) -> bits(8)

function LowByte h = Low(8, h)

/* A caller that names its width variable as its callee does, which Sail
   renames in the callee's instantiation, as a memory access of 'n bytes
   passes its word on. */

val Bytes : forall 'n, 'n > 0. (int('n), bits(8 * 'n)) -> bits(8 * 'n)

function Bytes (n, x) = x

val SameBytes : forall 'n, 'n > 0. (int('n), bits(8 * 'n)) -> bits(8 * 'n)

function SameBytes (n, x) = Bytes(n, x)

/* A bounded word's effective width can be selected by a numeric constraint
   and can include a power of the runtime index. */
val ConditionalMask : forall 'n, 1 <= 'n <= 5. int('n) -> bits(32)
function ConditionalMask(n) = {
    let count = sizeof(if 'n == 5 then 2 ^ 'n else 4);
    sail_zero_extend(sail_ones(count), 32)
}

/* Resize the success word at the call boundary, leaving the error and the
   register read in the machine computation unchanged. */
$include <result.sail>

register Ready : bool

val LoadBits : forall 'n, 'n > 0. int('n) -> result(bits(8 * 'n), bool)
function LoadBits(n) = if Ready then Ok(sail_ones(8 * n)) else Err(false)

function Load32() -> result(bits(32), bool) = LoadBits(4)

val OptionalBits : forall 'n, 'n > 0. (int('n), bool) -> option((bits(8 * 'n), bool))
function OptionalBits(n, present) = if present then Some((sail_ones(8 * n), present)) else None()

function Optional32(present : bool) -> option((bits(32), bool)) = OptionalBits(4, present)

val RepeatBytes : forall 'n, 'n > 0. int('n) -> bits(8 * 'n)
function RepeatBytes(n) = sail_ones(8 * n)

/* The result is let-bound and consumed at another width. */
function WidenRepeat() -> bits(64) = {
    let data = RepeatBytes(4);
    ZeroExtend(data, 64)
}

/* Neither concatenation nor the outer extension determines the width of
   the inner extension on its own. */
function ExtendThenAppend(low : bits(3)) -> bits(16) = {
    let extended = ZeroExtend(low, 8);
    ZeroExtend(extended @ 0b0, 16)
}

/* Comparing with slices constrains the operand widths to agree. */
function ClearFields(raw : bits(32)) -> bool = {
    let expected = 0b00;
    raw[3 .. 2] == expected & raw[1 .. 0] == expected
}

register Status : bits(32)

function CheckFields() -> unit = {
    let raw = Status;
    let expected : bits(2) = match 32 {
        32 => 0b00,
        _ => { assert(false); 0b10 }
    };
    assert(raw[3 .. 2] == expected);
    assert(raw[1 .. 0] == expected)
}

register WideStatus : bits(64)

function ReadWideStatus() -> bits(64) = WideStatus

function CheckUpperFields() -> unit = {
    let raw : bits(32) = match 64 {
        64 => ReadWideStatus()[63 .. 32],
        _ => { assert(false); 0x00000000 }
    };
    let expected = 0b10;
    assert(raw[3 .. 2] == expected);
    assert(raw[1 .. 0] == expected)
}

val BooleanMask : forall ('enabled : Bool). bool('enabled) -> bits(32)
function BooleanMask(enabled) =
    sail_zero_extend(sail_ones(sizeof(if 'enabled then 8 else 16)), 32)
