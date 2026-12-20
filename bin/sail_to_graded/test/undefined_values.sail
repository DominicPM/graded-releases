/* Undefined values: UNKNOWN words, integers and booleans, a variable
   declared with an undefined initial value and assigned on some paths, and
   an undefined record, all of which become the monad's choice operation. */

struct Result = {
    value : bits(32),
    valid : bool
}

val UnknownWord : unit -> bits(64)

function UnknownWord () = undefined

/* Sail requests an arbitrary real even when its result is ignored. */
function ReadUnspecifiedReal () -> real = undefined

function DiscardUnspecifiedReal () -> bool = {
    let _ : real = undefined;
    true
}

val get_16_random_bits = impure {lem: "plat_get_16_random_bits"} : unit -> bits(16)
function PlatformWord () -> bits(16) = get_16_random_bits()

val UnknownResult : unit -> Result

function UnknownResult () = undefined

val ChooseShift : bits(2) -> int

function ChooseShift selector = {
    shift : int = undefined;
    if selector == 0b00 then {
        shift = 0
    } else if selector == 0b01 then {
        shift = 12
    };
    return(shift)
}

val LoadResult : (bool, bits(32)) -> Result

function LoadResult (valid, data) = {
    let unknown : bits(32) = undefined;
    struct {
        value = if valid then data else unknown,
        valid = valid
    }
}
