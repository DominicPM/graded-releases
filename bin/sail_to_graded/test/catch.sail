/* Handlers see the state at the throw, pass ordinary results and faults,
   and rethrow an exception that no arm handles. */
union exception = { Fault : unit, Other : unit }
register Counter : int

val MayThrow : bool -> int
function MayThrow b = {
    Counter = Counter + 1;
    if b then throw(Fault()) else throw(Other())
}

val ReturnOrThrow : bool -> int
function ReturnOrThrow b = {
    if b then throw(Fault()) else return(9)
}

val Recover : bool -> int
function Recover b = try ReturnOrThrow(b) catch { Fault() => 4 }

val RecoverOne : bool -> int
function RecoverOne b = try MayThrow(b) catch { Fault() => 4 }

/* A handler that explicitly rethrows preserves the exception too. */
val Rethrow : bool -> int
function Rethrow b = try MayThrow(b) catch { e => throw(e) }

/* The return bypasses the catch and exits the function immediately. */
val Early : bool -> int
function Early b = {
    try {
        if b then return(1);
        Counter = 1
    } catch { e => throw(e) };
    return(2)
}

val EarlyHandler : bool -> int
function EarlyHandler b = {
    let v : int = try MayThrow(b) catch { Fault() => return(7) };
    Counter = v;
    return(v)
}

val EarlyOutside : bool -> int
function EarlyOutside b = {
    if b then return(1);
    let v : int = try MayThrow(b) catch { Fault() => 4, e => throw(e) };
    Counter = v;
    return(v)
}

val IsFault : exception -> bool
function IsFault e = match e { Fault() => true, _ => false }
val IsOther : exception -> bool
function IsOther e = match e { Other() => true, _ => false }
val HandleGuarded : bool -> int
function HandleGuarded b = try MayThrow(b) catch {
    next_handler_1 if IsFault(next_handler_1) => 3,
    e if IsOther(e) => 5,
    e => throw(e)
}

val EarlyLoopThenCatch : bool -> int
function EarlyLoopThenCatch b = {
    foreach (i from 0 to 3 by 1 in inc) {
        Counter = Counter + 1;
        if b then return(i);
        ()
    };
    let v : int = try MayThrow(b) catch { Fault() => 4, e => throw(e) };
    Counter = v;
    return(v)
}
