/* Word operations whose concrete width is known only from a register. */
register Counter : bits(8)
register Other : bits(8)

val ResetWord : unit -> unit
function ResetWord () = { Counter = 0x01 }

val AddWord : unit -> unit
function AddWord () = { Counter = Counter + Other }

/* The branch proves the input width is eight, but the Graded parameter
   keeps its polymorphic carrier. */
val StoreByte : forall 'n, 'n > 0. (bits(8 * 'n), int('n)) -> unit
function StoreByte(data, n) = {
    if n == 1 then Counter = data
}
