/* Loops: bounded foreach loops counting up and down, one with an early
   return and one accumulating into a mutable variable, and a while loop
   with a termination measure, as in the model's builtins and FloorPow2,
   whose measure bounds its iterations and whose carried variable stays
   a natural number. DoubleFloorPow2, its caller, is defined before it.
   The pure HighestSetBit, whose loop returns early, is a value of a sum
   that a fold_early ends at the first return, sequenced with let ← under
   the notation's bundle, and given as its result by pure_body. An UNKNOWN
   word that a loop fills in, as RBIT's result, is ascribed its width. */

val HighestSetBit : forall 'N, 'N >= 0. bits('N) -> int

function HighestSetBit x = {
    foreach (i from ('N - 1) to 0 by 1 in dec) {
        if [x[i]] == 0b1 then {
            return(i)
        };
        ()
    };
    return(negate(1))
}

val BitCount : forall 'N, 'N >= 0. bits('N) -> int

function BitCount x = {
    result : int = 0;
    foreach (i from 0 to ('N - 1) by 1 in inc) {
        if [x[i]] == 0b1 then {
            result = result + 1
        };
        ()
    };
    return(result)
}

val FloorPow2 : forall 'x, 'x >= 0. int('x) -> nat

val DoubleFloorPow2 : forall 'x, 'x >= 0. int('x) -> int

function DoubleFloorPow2 x = 2 * FloorPow2(x)

termination_measure FloorPow2 while x - pow2(n)

function FloorPow2 x = {
    n : {'n, 'n > 0. int('n)} = 1;
    if x == 0 then {
        return(0)
    };
    while x >= pow2(n) do {
        n = n + 1
    };
    let 'n = n;
    let r = 2 ^ (n - 1);
    assert(r >= 0);
    return(r)
}

val LowestSetBit : forall 'N, 'N >= 0. bits('N) -> int

function LowestSetBit x = {
    result : int = 'N;
    foreach (i from ('N - 1) to 0 by 1 in dec) {
        if [x[i]] == 0b1 then {
            result = i
        };
        ()
    };
    return(result)
}

register Counter : bits(8)

val Tick : int -> unit

function Tick n = {
    foreach (i from 1 to n by 1 in inc) {
        Counter = Counter + 0x01
    }
}

val Untick : int -> unit

function Untick n = {
    foreach (i from n - 1 to 1 by 1 in dec) {
        Counter = Counter + 0x02
    }
}

register Reversed : bits(8)

val ReverseDigits : bits(8) -> unit

function ReverseDigits x = {
    result : bits(8) = undefined;
    foreach (i from 0 to 7 by 1 in inc) {
        result[7 - i] = x[i]
    };
    Reversed = result
}

register Tally : bits(8)

val CountDigits : bits(8) -> unit

function CountDigits x = {
    ones : int = 0;
    zeros : int = 0;
    seen : bits(8) = 0x00;
    foreach (i from 0 to 7 by 1 in inc) {
        if [x[i]] == 0b1 then ones = ones + 1 else zeros = zeros + 1;
        seen = seen | Tally
    };
    assert(ones + zeros == 8);
    Tally = seen
}
