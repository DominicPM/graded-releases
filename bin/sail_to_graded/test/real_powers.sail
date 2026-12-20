/* Integer powers of reals: Sail's reals are translated as rationals, and
   pow_real as the total integer power of a field, which agrees with the
   natural power at natural exponents and inverts at negative ones (a negative
   power of zero is zero, where Sail leaves the quotient by zero unspecified). */

val pow_real = pure "real_power" : (real, int) -> real

val Scale : int -> real
function Scale(n) = pow_real(2.0, n)

val Power : (real, int) -> real
function Power(x, n) = pow_real(x, n)

$include <real.sail>

function RealMagnitude(x : real) -> real = abs_real(x)
