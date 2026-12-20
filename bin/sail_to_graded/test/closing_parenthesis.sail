/* The closing bracket of a chain of bindings counts in the width of its last
   line: Combine's chain, which would end in column 100 without it, is broken
   into one binding to a line. */

register Alpha : bits(8)

register Beta : bits(8)

val Combine : bits(8) -> bits(8)

function Combine p = Alpha | Beta | p
