/* A sliced word expression retains the width Sail assigned to it, even
   where its generated resize does not determine that width. */
val SliceConcat : (bits(8), bits(8)) -> bits(4)
function SliceConcat (high, low) = (high @ low)[7 .. 4]

val SliceWord : bits(16) -> bits(4)
function SliceWord x = x[7 .. 4]

/* A nested update needs the original width of its sliced target. */
bitfield Segment : bits(64) = { DATA : 55..8 }
register SegmentRegister : Segment
val UpdateSegment : bits(16) -> unit
function UpdateSegment value = { SegmentRegister[DATA][15..0] = value }
