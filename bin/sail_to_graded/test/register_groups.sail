/* The state has some direct register fields and a record for each group,
   in the order of the table. A register is still a lens that functions read
   and write by name, as a whole, by a field or by an element. A rule's
   pattern may match several registers, and the vector register's length is
   a fact about its group's record. */

bitfield ControlType : bits(8) = {
    Enable : 0,
    Mode : 3 .. 2
}

register R0 : bits(64)

register R1 : bits(64)

register Flags : bits(4)

register Table : vector(4, bits(32))

register Control : ControlType

val Move : unit -> unit

function Move () = {
    R0 = R1;
    Flags = Flags
}

val First : unit -> bits(32)

function First () = Table[0]

val SetFirst : bits(32) -> unit

function SetFirst value = {
    Table[0] = value
}

val Enable : bits(2) -> unit

function Enable mode = {
    Control[Enable] = 0b1;
    Control[Mode] = mode
}

/* A selected reference retains the lens of its register group for
   both reading and writing. */
function Selected(first : bool) -> register(bits(64)) =
    if first then ref R0 else ref R1

function ReadAt(target : register(bits(64))) -> bits(64) = *target

function WriteAt(target : register(bits(64)), contents : bits(64)) -> unit =
    *target = contents

function ReplaceSelected(first : bool, contents : bits(64)) -> bits(64) = {
    let target = Selected(first);
    let previous = ReadAt(target);
    WriteAt(target, contents);
    previous
}
