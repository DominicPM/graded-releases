register Counter : int
val FindWhile : int -> int
termination_measure FindWhile while n
function FindWhile x = {
    n : int = x;
    while n > 0 do {
        Counter = Counter + 1;
        if n == 2 then return(n);
        n = n - 1
    };
    return(0)
}

val FindUntil : int -> int
termination_measure FindUntil repeat n
function FindUntil x = {
    n : int = x;
    repeat {
        Counter = Counter + 1;
        if n == 2 then return(n);
        n = n - 1
    } until n <= 0;
    return(0)
}

val FindInCondition : int -> int
termination_measure FindInCondition while n
function FindInCondition x = {
    n : int = x;
    while { if n == 2 then return(n); n > 0 } do {
        Counter = Counter + 1;
        n = n - 1
    };
    return(0)
}

val FindInUntilCondition : int -> int
termination_measure FindInUntilCondition repeat n
function FindInUntilCondition x = {
    n : int = x;
    repeat {
        Counter = Counter + 1;
        n = n - 1
    } until { if n == 2 then return(n); n <= 0 };
    return(0)
}
