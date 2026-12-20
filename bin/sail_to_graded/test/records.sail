/* Records: a structure with word, boolean and enumeration fields, as the
   model's ProcState and FaultRecord are, with construction, a field read
   and a functional field update. */

enum Fault = {Fault_None, Fault_Alignment, Fault_Permission}

struct FaultRecord = {
    statuscode : Fault,
    vaddress : bits(64),
    write : bool,
    level : int
}

val NoFault : bits(64) -> FaultRecord

function NoFault vaddress = struct {
    statuscode = Fault_None,
    vaddress = vaddress,
    write = false,
    level = 0
}

val IsFault : FaultRecord -> bool

function IsFault fault = fault.statuscode != Fault_None

val AlignmentFault : (FaultRecord, bool) -> FaultRecord

function AlignmentFault (fault, write) = {
    var result = fault;
    result.statuscode = Fault_Alignment;
    result.write = write;
    return(result)
}

val WithLevel : (FaultRecord, int) -> FaultRecord

function WithLevel (fault, level) = {fault with level = level}

function AlignmentLevel(fault : FaultRecord) -> int =
    match fault {
        struct FaultRecord { level = level, statuscode = Fault_Alignment, write = _, vaddress = _ } => level,
        _ => -1
    }
