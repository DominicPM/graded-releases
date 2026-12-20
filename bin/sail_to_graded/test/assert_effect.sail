/* An assertion that the values of a branch falsify still evaluates an
   operand that Sail evaluates before the one that decides it: the check,
   which can throw, runs before the width comparison fails, so the
   exception it throws is not lost. An operand that Sail never evaluates,
   after a false first operand, is not translated. */
union exception = { Refused : unit }
register Enabled : bool

val Permitted : unit -> bool
function Permitted () = {
    if Enabled then true else throw(Refused())
}

val Store : forall 'datasize, 'datasize in {32, 64}. int('datasize) -> unit
function Store datasize = {
    assert(Permitted() & datasize == 16);
    assert(datasize == 16 & Permitted())
}
