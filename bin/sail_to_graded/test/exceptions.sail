/* Exceptions: the ASL exception union, a function that throws, a
   predicate on exceptions, and a try/catch that recovers from one case and
   rethrows the others, as the model's decode and execute loop does. */

union exception = {
    Error_Undefined : unit,
    Error_See : string,
    Error_ReservedEncoding : unit,
    Error_ExceptionTaken : unit
}

val IsUNDEFINED : exception -> bool

function IsUNDEFINED ex = match ex {
    Error_Undefined() => true,
    _ => false
}

val ReservedEncoding : unit -> unit

function ReservedEncoding () = throw(Error_ReservedEncoding())

val CheckOpcode : bits(4) -> bits(4)

function CheckOpcode opcode = {
    if opcode == 0b1111 then {
        throw(Error_Undefined())
    };
    if opcode == 0b1110 then {
        ReservedEncoding()
    };
    return(opcode)
}

val DecodeOrDefault : bits(4) -> bits(4)

function DecodeOrDefault opcode = {
    try CheckOpcode(opcode) catch {
        Error_ReservedEncoding() => 0b0000,
        ex => throw(ex)
    }
}

val Stop : bits(4) -> unit

function Stop opcode = {
    if opcode == 0b1111 then {
        exit()
    }
}
