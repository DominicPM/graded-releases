/* Keep cases and construction consistent on both sides of a group boundary. */
union Operation = {
    Halt : unit,
    Load : bits(8),
    Reserved1 : unit,
    Reserved2 : unit,
    Reserved3 : unit,
    Reserved4 : unit,
    Reserved5 : unit,
    Reserved6 : unit,
    Reserved7 : unit,
    Reserved8 : unit,
    Reserved9 : unit,
    Reserved10 : unit,
    Reserved11 : unit,
    Reserved12 : unit,
    Reserved13 : unit,
    Reserved14 : unit,
    Reserved15 : unit,
    Reserved16 : unit,
    Reserved17 : unit,
    Reserved18 : unit,
    Reserved19 : unit,
    Reserved20 : unit,
    Reserved21 : unit,
    Reserved22 : unit,
    Reserved23 : unit,
    Reserved24 : unit,
    Reserved25 : unit,
    Reserved26 : unit,
    Reserved27 : unit,
    Reserved28 : unit,
    Reserved29 : unit,
    Reserved30 : unit,
    Store : (bits(8), bool),
    Resume : unit
}

function MakeOperation(load : bool, value : bits(8)) -> Operation =
    if load then Load(value) else Store(value, true)

function StopOperation(halt : bool) -> Operation = if halt then Halt() else Resume()

function ReadOperation(op : Operation) -> bits(8) = match op {
    Load(value) => value,
    Store(value, enabled) => if enabled then value else 0x00,
    Resume() => 0xFF,
    _ => 0x00
}

function SameOperation(left : Operation, right : Operation) -> bool = left == right
