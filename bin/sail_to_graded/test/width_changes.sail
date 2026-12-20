/* Widths that are differences and quotients of width variables, as the
   ASL writes a word without its top bit, the low half of a word and a
   field between two positions: each signature's change of variables
   solves such a width for one of its variables, where Sail's constraints
   show it sound, and a call resizes the words whose widths it writes
   otherwise. */

val DropTop : forall 'N, 'N >= 2. bits('N) -> bits('N - 1)

function DropTop x = x['N - 2 .. 0]

val DropTopWord : bits(64) -> bits(63)

function DropTopWord x = DropTop(x)

val LowHalf : forall 'N, 'N in {16, 32, 64}. bits('N) -> bits(div('N, 2))

function LowHalf x = x[ediv_nat('N, 2) - 1 .. 0]

val LowHalfWord : bits(64) -> bits(32)

function LowHalfWord x = LowHalf(x)

val Field : forall 'msb 'lsb, 0 <= 'lsb & 'lsb <= 'msb & 'msb < 64. (bits(64), int('msb), int('lsb)) -> bits('msb - 'lsb + 1)

function Field (x, msb, lsb) = x[msb .. lsb]

val Nibble : bits(64) -> bits(4)

function Nibble x = Field(x, 7, 4)

/* An odd width has no half: the change of variables is not sound, and the
   function is left out. */

val OddHalf : forall 'N, 'N in {15, 16}. bits('N) -> bits(div('N, 2))

function OddHalf x = x[ediv_nat('N, 2) - 1 .. 0]

/* A width of a body that its signature does not write: the exclusive or
   of the top and bottom N - 1 digits is passed to an actual finite word
   function at that width, rather than resized to N. */

val WordValue : forall 'N, 'N >= 0. bits('N) -> int

function WordValue x = UInt(x)

val XorUpper : forall 'N, 1 <= 'N - 1. bits('N) -> int

function XorUpper x = WordValue(xor_vec(x['N - 1 .. 1], x['N - 2 .. 0]))

val XorUpperWord : bits(64) -> int

function XorUpperWord x = XorUpper(x)

/* A call at a width that a parameter gives is translated once for each
   parameter value and passes a word at the corresponding width. */

val XorSliced : forall 'datasize, 'datasize in {32, 64}. (bits(64), int('datasize)) -> int

function XorSliced (x, datasize) = {
    let operand : bits('datasize) = x['datasize - 1 .. 0];
    XorUpper(operand)
}

/* The payload has a runtime width. The call must still specialize the
   reparameterized result at the widths admitted by the assertion. */
val RestoreLow : forall 'w 'n, 'w >= 2 & 'n >= 0.
  (bits('n), bits('w)) -> bits('w)
function RestoreLow(payload, identity) = {
    let low : bits('w - 1) = identity['w - 2 .. 0];
    if UInt(payload) == 0 then identity else low @ 0b0
}

val RestoreAtRuntime : forall 'w, 'w >= 0. (bits('w), nat) -> bits('w)
function RestoreAtRuntime(identity, size) = {
    let 'payload_width = size;
    let payload : bits('payload_width) = undefined;
    assert(constraint('w in {8, 16}));
    RestoreLow(payload, identity)
}
