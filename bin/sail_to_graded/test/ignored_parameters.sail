/* Wildcards are ordinary arguments, including when a local uses the
   generated name or another argument supplies a word's width. */
val discard_pair : (int, bits(32)) -> int
function discard_pair(_, _) = 3

val preserve_second : (int, int) -> int
function preserve_second(_, unused_argument_1) = unused_argument_1

val discard_word : forall 'n, 'n > 0. (bits('n), bits('n)) -> bits('n)
function discard_word(_, x) = x

/* The Arm model's unallocated A64 decoders ignore their PC and opcode and
   throw the undefined-instruction exception. */
union exception = { Error_Undefined : unit }
val Unallocated : (int, bits(32)) -> unit
function Unallocated(_, _) = throw(Error_Undefined())
val Decode : (int, bits(32)) -> unit
function Decode(pc, opcode) = Unallocated(pc, opcode)
