/* Functions divided into theories by subject: each function is in the
   first subject whose roots reach it, so that a subject depends only on
   those before it, and a function that no subject reaches is in Other. */

let LowNibble : bits(8) = 0x0f

val Leaf : bits(8) -> bits(8)

function Leaf x = x & LowNibble

val Middle : bits(8) -> bits(8)

function Middle x = Leaf(x) | 0x80

val Top : bits(8) -> bits(8)

function Top x = Middle(Leaf(x))

function MiddleSigned(n : int) -> bool = n < 0

function TopSigned() -> bool = MiddleSigned(89)

val Inverse : bits(8) -> bits(8)

function Inverse x = not_vec(x)

val Alone : bits(8) -> bits(8)

function Alone x = Inverse(x)

val Unrelated : bits(8) -> bits(8)

function Unrelated x = xor_vec(x, 0xff)
