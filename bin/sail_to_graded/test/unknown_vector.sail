/* Sail chooses the element of an UNKNOWN vector once. Its Lem primitive
   repeats that value at each entry, including in a record field. */

struct Header = {
  Count : int,
  Flag : bool
}

struct Frame = {
  Count : int,
  Words : vector(4, bits(64))
}

register Slot : Frame

val Size : unit -> int

function Size () = Slot.Count
