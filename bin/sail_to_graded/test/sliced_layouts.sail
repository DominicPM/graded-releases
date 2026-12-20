/* A slice keeps a register layout that it reaches only through the
   functions Sail generates for it: ESRType is the type of no register, and
   is reached only by its constructor Mk_ESRType and its field getters.
   Unreached is outside the slice. */

bitfield ESRType : bits(64) = {
    EC : 31 .. 26,
    ISS : 24 .. 0
}

val Syndrome : bits(64) -> ESRType

function Syndrome value = Mk_ESRType(value)

val ExceptionClass : bits(64) -> bits(6)

function ExceptionClass value = Syndrome(value)[EC]

val SpecificSyndrome : ESRType -> bits(25)

function SpecificSyndrome esr = esr[ISS]

val Unreached : unit -> int

function Unreached () = 0
