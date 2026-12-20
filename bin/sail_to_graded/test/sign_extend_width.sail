/* The intermediate result of a width-changing word expression needs its
   source width before it can be sign extended. */
val ExtendConcat : (bits(19), bits(2)) -> bits(64)
function ExtendConcat (high, low) = SignExtend(high @ low, 64)

val ExtendWord : bits(21) -> bits(64)
function ExtendWord x = SignExtend(x, 64)

/* Zero extension also needs the source width of an ambiguous operand. */
val ZeroExtendLiteral : unit -> bits(64)
function ZeroExtendLiteral() = ZeroExtend(0x0800009f, 64)

val ZeroExtendSlice : bits(32) -> bits(64)
function ZeroExtendSlice(x) = ZeroExtend(x[15 .. 8], 64)

val ZeroExtendConcat : (bits(19), bits(2)) -> bits(64)
function ZeroExtendConcat(high, low) = ZeroExtend(high @ low, 64)
