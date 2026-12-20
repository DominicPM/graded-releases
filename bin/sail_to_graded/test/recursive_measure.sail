/* Explicit recursion limits become checked well-founded Graded functions,
   retaining both successful execution and exhausted-limit failure. */
val Count : nat -> nat
function Count n = if n == 0 then 0 else Count(n - 1)
termination_measure Count(n) = n

val Accumulate : (nat, nat) -> nat
function Accumulate(n, total) = if n == 0 then total else Accumulate(n - 1, total + n)
termination_measure Accumulate(n, _) = n

register MeasuredCounter : int
function MeasuredTick(n : nat) -> unit =
  if n == 0 then () else { MeasuredCounter = MeasuredCounter + 1; MeasuredTick(n - 1) }
termination_measure MeasuredTick(n) = n

/* A measured helper retains a unit argument alongside its recursion limit. */
function CountWithUnit((), n : nat) -> nat =
  if n == 0 then 0 else CountWithUnit((), n - 1)
termination_measure CountWithUnit(_, n) = n

/* The limit guard is also outside the scope of an early return. */
function MeasuredExit(n : nat) -> nat = {
    if n == 0 then return(0);
    if MeasuredCounter == 0 then {
        if n == 1 then return(1);
        MeasuredCounter = MeasuredCounter + 1
    };
    MeasuredExit(n - 1)
}
termination_measure MeasuredExit(n) = n

/* Recursion changes the input width but keeps the result word's width.
   The source assertion remains after the generated limit check. */
val Lane0 : forall 'n 'lane, 1 <= 'lane & 'lane <= 'n. (bits('n), int('lane)) -> bits('lane)
function Lane0(input, lane) = {
  assert(lane != 2);
  if 'n == lane then input[lane - 1 .. 0] else Lane0(input['n - 2 .. 0], lane)
}
termination_measure Lane0(input, _) = bitvector_length(input)

function FirstByte(input : bits(16)) -> bits(8) = Lane0(input, 8)
