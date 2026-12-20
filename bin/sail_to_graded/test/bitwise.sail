/* Bitwise operations, after ROR: an operand of a bitwise operator that
   is itself an operation is bracketed, as in (x >> m) OR (x << n), so
   that no reader needs the precedence of the shifts against OR. */

val Rotate : forall 'N 'shift, ('N > 0 & 'shift >= 0). (bits('N), int('shift)) -> bits('N)

function Rotate (x, shift) = {
    if shift == 0 then x else
      let 'm = emod_nat(shift, 'N) in sail_shiftright(x, m) | sail_shiftleft(x, 'N - m)
}
