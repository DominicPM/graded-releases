/* A function called at a width whose own signature the translation changes:
   Inner has a word of width 'N - 1 in its body, so its 'N is a new variable
   plus one, and Outer, which passes its 'N on, is changed in the same way (as
   FPRound__2 is by FPRoundBase__1). */

val Inner : forall 'N, 'N in {16, 32, 64}. (bits('N), int('N)) -> bits('N)

function Inner (x, n) = {
    let low : bits('N - 1) = x[n - 2 .. 0];
    low @ 0b1
}

val Outer : forall 'N, 'N in {16, 32, 64}. (bits('N), int('N)) -> bits('N)

function Outer (x, n) = Inner(x, n)

register Seed : bits(16)

val Effectful : forall 'N, 'N in {16, 32, 64}. (bits('N), int('N)) -> bits('N)

function Effectful (x, n) = {
    let low : bits('N - 1) = x[n - 2 .. 0];
    low @ Seed[0 .. 0]
}

val Literal : unit -> bits(64)

function Literal () = Effectful(Zeros(64), 64)
