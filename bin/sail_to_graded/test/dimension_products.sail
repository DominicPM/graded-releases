/* A width that is a product of a literal and a run-time width is written with
   the literal first, whichever way Sail writes it, and a call at a known size
   writes the product at that size, 8 × 8, and resizes to the width the caller
   has, which Graded does not solve for. */

val Fetch : forall 'size, 'size > 0. (int('size), bits(8)) -> bits(8 * 'size)

function Fetch (size, b) = replicate_bits(b, size)

val Fetch_Reversed : forall 'size, 'size > 0. (int('size), bits(8)) -> bits('size * 8)

function Fetch_Reversed (size, b) = replicate_bits(b, size)

val Store : forall 'size, 'size > 0. (int('size), bits(8 * 'size)) -> bits(8)

function Store (size, data) = data[7 .. 0]

val Load : bits(8) -> bits(64)

function Load b = Fetch(8, b)

val Load_Pair : bits(8) -> (bool, bits(32))

function Load_Pair b = {
    let (flag, word) : (bool, bits(8 * 4)) = (true, Fetch(4, b));
    (flag, word)
}

val Load_Reversed : bits(8) -> bits(16)

function Load_Reversed b = Fetch_Reversed(2, b)

val Save : bits(64) -> bits(8)

function Save x = Store(8, x)
