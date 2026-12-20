/* The source call refines this integer-valued model function to a
   nonnegative result when both arguments are unsigned words. */
val SourceMax : forall 'n 'm. (int('n), int('m)) -> {'o, ('n <= 'm & 'o == 'm) | ('n > 'm & 'o == 'n). int('o)}
function SourceMax (n, m) = if n <= m then m else n

val UnsignedMaximum : (bits(8), bits(8)) -> bits(8)
function UnsignedMaximum (x, y) = {
  let 'result = SourceMax(UInt(x), UInt(y));
  result[7 .. 0]
}

/* Unrefined signed calls must remain integers, including negative results. */
val SignedMaximum : (int, int) -> int
function SignedMaximum (x, y) = SourceMax(x, y)

/* A refined result of an effectful call is converted inside the monad. */
register Counter : int
val SourceEcho : forall 'n. int('n) -> int('n)
function SourceEcho n = { Counter = 1; return(n) }
val EffectUnsigned : bits(8) -> bits(8)
function EffectUnsigned x = {
  let 'result = SourceEcho(UInt(x));
  result[7 .. 0]
}

val EffectSigned : int -> int
function EffectSigned n = SourceEcho(n)

/* Signed and unsigned alternatives agree on the carrier of the match. */
enum NumberEncoding = {TwosComplement, Unsigned}

val ReadNumber : (NumberEncoding, bits(8)) -> int
function ReadNumber (encoding, bits) = {
  let result : int = match encoding {
    TwosComplement => SInt(bits),
    Unsigned => UInt(bits)
  };
  result + 1
}
