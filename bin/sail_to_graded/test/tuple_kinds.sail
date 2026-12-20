/* The components of a returned tuple have the kinds of the declared result,
   not those of each branch: 16 - c and c - 1 are naturals where the other
   branches' components are integers, and the tuple's type is a pair of
   integers. */

val Breakpoints : unit -> int

function Breakpoints () = 6

val Contexts : unit -> int

function Contexts () = 2

val Range : unit -> (int, int)

function Range () = {
    let 'b = Breakpoints();
    let 'c = Contexts();
    if b <= 16 then {
        return((b - c, b - 1))
    } else if c <= 16 then {
        return((16 - c, 15))
    } else {
        return((0, c - 1))
    }
}

/* The same without an early return. */
val Choose : unit -> (int, int)

function Choose () = {
    let 'c = Contexts();
    if c <= 16 then (16 - c, 15) else (0, c - 1)
}

/* Erasing a numeric existential in the result leaves an integer product. */
val CheckedPair : forall 'width, 'width > 0 . int('width) ->
    {'count 'size, 'count > 0 & 'size > 0 . (int('count), int('size))}

function CheckedPair(width) = {
    assert(width > 0);
    (width, width)
}

function AddCheckedPair() -> nat = {
    let (count, size) = CheckedPair(5);
    count + size
}
