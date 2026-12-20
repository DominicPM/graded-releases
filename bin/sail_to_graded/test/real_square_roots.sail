/* This unchanged source is translated with and without the optional
   correspondence for Sail's rational square-root implementation. */

$include <real.sail>

val Root : real -> real
function Root(x) = sqrt(x)

/* Neither cast fixes the Graded carrier of the quotient. */
function RoundRatio (numerator : int, denominator : int) -> int = {
    let ratio = to_real(numerator) / to_real(denominator);
    let rounded = floor(ratio);
    let error = ratio - to_real(rounded);
    if error > 0.5 then rounded + 1 else rounded
}

function FloorQuotient(value : int) -> int = floor(to_real(value) / to_real(32))
