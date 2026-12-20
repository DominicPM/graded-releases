/* Unresolved unit calls are refused, while defined pure unit calls remain
   available to callers. */

register PC : bits(64)

val announce_target = pure "announce_target" : bits(64) -> unit

val Observe : bits(64) -> unit

function Observe target = {
    let _ = target;
    ()
}

val Jump : bits(64) -> unit

function Jump target = {
    print_endline("branch");
    announce_target(target);
    Observe(target);
    PC = target
}

val Recognised : bool -> bool

function Recognised known = {
    if not_bool(known) then {
        print_endline("an unrecognised key")
    };
    known
}

val CallObserve : bits(64) -> unit
function CallObserve target = Observe(target)
