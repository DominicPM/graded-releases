/* A register whose name is that of the accessor of a field of a register
   layout is refused until a curated entry names it: the field S of TTBR9_Type
   has the accessor ttbr9_s, which the register TTBR9_S would also be named.
   The register TTBR0_S, whose entry in the curated names is ttbr0_secure,
   is named so beside the accessor ttbr0_s. */

bitfield TTBR0_Type : bits(64) = {
    S : 0,
    BADDR : 47 .. 1
}

bitfield TTBR9_Type : bits(64) = {
    S : 0,
    BADDR : 47 .. 1
}

register TTBR0_S : TTBR0_Type

register TTBR9_S : TTBR9_Type

val Secure : unit -> bits(1)

function Secure () = TTBR0_S[S]

val Other : unit -> bits(1)

function Other () = TTBR9_S[S]
