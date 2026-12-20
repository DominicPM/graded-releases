register Counter : bits(8)
val First : bits(8) -> int
function First x = {
    foreach (i from 0 to 7 by 1 in inc) {
        Counter = Counter + 0x01;
        if [x[i]] == 0b1 then return(i);
        ()
    };
    return(-1)
}

/* The initial natural is aliased as an integer that the loop updates. */
function CountSigned(start : nat, count : nat) -> int = {
    var cursor : int = start;
    if count > 0 then {
        foreach (i from 1 to count) {
            Counter = Counter + 0x01;
            cursor = cursor + 1
        }
    };
    cursor
}
