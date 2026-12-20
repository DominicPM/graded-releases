val ScatteredA : nat -> nat
val ScatteredB : nat -> nat
scattered function ScatteredA
scattered function ScatteredB
function clause ScatteredA(n) = if n == 0 then 0 else ScatteredB(n - 1)
function clause ScatteredB(n) = if n == 0 then 0 else ScatteredA(n - 1)
end ScatteredA
end ScatteredB
termination_measure ScatteredA(n) = n
termination_measure ScatteredB(n) = n
