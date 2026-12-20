/* A recursive Sail function must not become a self-referencing Graded def. */
val Decrease : nat -> nat
function Decrease n = if n == 0 then 0 else Decrease(n - 1)

val UseDecrease : nat -> nat
function UseDecrease n = Decrease(n)

val EvenCycle : nat -> bool
val OddCycle : nat -> bool
function EvenCycle n = if n == 0 then true else OddCycle(n - 1)
function OddCycle n = if n == 0 then false else EvenCycle(n - 1)

val UseEvenCycle : nat -> bool
function UseEvenCycle n = EvenCycle(n)

/* The generated state supplies Gate. Reading it does not rerun the
   initializer, so only the source initialization graph is cyclic. */
val InitializeGate : unit -> bool
val ReadGate : unit -> bool
register Gate : bool = InitializeGate()
function InitializeGate () = ReadGate()
function ReadGate () = Gate

/* Constant propagation creates the first copy at a written call site
   and another copy from a call inside that generated body. */
val PropagateFirst : (bool, bool, nat) -> nat
val PropagateSecond : (bool, nat) -> nat
function PropagateFirst(enter, stop, n) = {
    let present = if n == 0 then None() else Some(n);
    if enter then
        match present {
            Some(value) => PropagateSecond(stop, value),
            None() => 0
        }
    else n
}
function PropagateSecond(stop, n) =
    if stop then n + 1 else PropagateFirst(true, true, n)
$option --const-prop-mutrec PropagateSecond
