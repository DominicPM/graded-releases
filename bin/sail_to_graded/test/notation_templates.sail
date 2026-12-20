/* Notation templates: the binding table writes the role of abs_real as the
   template |·|, so an application is written as the absolute value |x|.
   The template is atomic, so it is never parenthesised, as an argument or
   an operand, and its argument is written at the loosest level against
   its bars, nested or open to the right as it may be, as the prover
   prints the notation. The application is not abbreviated to its
   function, which the template does not name, and a long one is broken
   inside its bars. */

$include <real.sail>

val pow_real = pure "real_power" : (real, int) -> real

function Distance(x : real, y : real) -> real = abs_real(x - y)

function Nested(x : real, y : real) -> real = abs_real(abs_real(x) - y) + abs_real(y - abs_real(x))

function Negated(x : real) -> real = abs_real(neg_real(x))

function Operand(x : real, n : int) -> real = pow_real(abs_real(x), n) * abs_real(x)

function Small(x : real) -> bool = abs_real(x) < 0.5

function Chosen(c : bool, x : real, y : real) -> real = abs_real(if c then x else y)

function Spread(first : real, second : real, third : real, fourth : real) -> real =
  abs_real(first * second * third * fourth - (first + second + third + fourth) * (first - second - third - fourth))
