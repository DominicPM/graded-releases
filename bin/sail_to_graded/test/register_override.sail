/* A register's entry keyed `register Name` renames the register alone: the
   register _P, whose mechanical name p would be that of the parameter p, is
   named sve_p, while the parameter keeps its own name. */

register _P : vector(16, bits(8))

val Select : (bits(8), int) -> bits(8)

function Select (p, n) = {
    if n == 0 then p else _P[0]
}
