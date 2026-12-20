/* A natural result used at an integer: a computation whose result is a
   natural, as Limit's is, is converted where the Sail variable it is assigned
   to or the branch of the conditional it ends is an integer. */

register Mode : bits(1)

val Limit : unit -> {32, 36, 40}

function Limit () = if Mode == 0b1 then 36 else 40

val Chosen : bool -> int

function Chosen flag = {
    chosen : int = 0;
    if flag then {
        chosen = if Limit() < 40 then 7 else 9
    } else {
        chosen = Limit()
    };
    chosen
}

val Remaining : bool -> int

function Remaining flag = {
    remaining : int = Limit();
    if flag then {
        remaining = 5
    };
    64 - remaining
}

val Passed : unit -> int

function Passed () = Limit()

val Offset : int -> int

function Offset n = n - Limit()

/* A natural given to an integer field of a record, whether built or updated,
   is converted too. */
struct Sized = {
    size : int,
    tag : bits(2)
}

let Twelve : int(12) = 12

val Build : unit -> Sized

function Build () = struct { size = Twelve, tag = 0b00 }

val Grow : Sized -> Sized

function Grow s = { s with size = Twelve }

/* A non-negative refinement still occupies an integer field. A natural
   alias, on the other hand, occupies a natural field. */
type granule = range(0, 16)
type count = nat

struct Granules = {
    exponent : granule,
    entries : count
}

function MakeGranules () -> Granules =
    struct { exponent = Twelve, entries = Twelve }

function UpdateGranules (granules : Granules) -> Granules =
    { granules with exponent = Twelve, entries = Twelve }

function GranuleIndex (granules : Granules) -> nat = granules.exponent

function GranuleCount (granules : Granules) -> nat = granules.entries
