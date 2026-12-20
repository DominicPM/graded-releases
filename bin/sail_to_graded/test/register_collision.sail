/* A register renamed by its entry keyed `register Name` collides on its final
   name alone: the function P and the register _P, whose mechanical names are
   both p, are named p and sve_p, and neither is left out. */

register _P : vector(16, bits(8))

val P : bits(8) -> bits(8)

function P x = x

val Select : unit -> bits(8)

function Select () = P(_P[0])
