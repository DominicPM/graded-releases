/* Euclidean division of integers. By a divisor that Sail proves
   positive, the quotient and remainder are the floored ones, and the
   remainder is a natural number; a division by a divisor that may be
   negative or zero is refused, not translated. */

val EuclideanQuotient : forall 'd, 'd > 0. (int, int('d)) -> int

function EuclideanQuotient (x, d) = ediv_int(x, d)

val Remainder : forall 'd, 'd > 0. (int, int('d)) -> int

function Remainder (x, d) = emod_int(x, d)

val SignedQuotient : (int, int) -> int

function SignedQuotient (x, y) = ediv_int(x, y)

val SignedRemainder : (int, int) -> int

function SignedRemainder (x, y) = emod_int(x, y)
