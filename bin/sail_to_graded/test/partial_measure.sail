/* A measured cutpoint and an unmeasured helper form one recursive group.
   Sail's explicit-measure rewrite must not invent #rec#Helper. */
val Measured : nat -> nat
val Helper : nat -> nat
function Measured(n) = if n == 0 then 0 else Helper(n - 1)
function Helper(n) = Measured(n)
termination_measure Measured(n) = n

function Caller(n : nat) -> nat = Measured(n)
function Independent(n : nat) -> nat = n + 1
