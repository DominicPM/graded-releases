/* A test whose truth value is named condition or test takes the next
   numbered name when variables of both names are in use, as in the model's
   AuthIA (GuardedPair). */

register Mode : bits(2)

register Flags : bits(8)

val GuardedPair : (bool, bool) -> bool

function GuardedPair (condition, test) = {
    result : bool = false;
    if Mode[0 .. 0] == 0b1 & Flags[1 .. 1] == 0b0 then {
        result = condition & test
    } else {
        result = condition | test
    };
    result
}

register Enabled : bool

function ReadEnabled() -> bool = Enabled

function CheckModePair(expected : bits(2)) -> unit =
    assert(ReadEnabled() & (Mode[1 .. 1] @ Mode[0 .. 0]) == expected)
