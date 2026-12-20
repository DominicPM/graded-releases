/* Digits: a one-digit field of a record is a truth value, and two such
   digits are compared as truth values, as ConditionHolds compares the
   N and V flags; and a slice compared with a literal is read at the
   slice's width. */

struct Flags = {
    N : bits(1),
    V : bits(1)
}

val SignedLess : Flags -> bool

function SignedLess flags = flags.N != flags.V

val SignedAtLeast : Flags -> bool

function SignedAtLeast flags = flags.N == flags.V

val Overflowing : bits(4) -> bool

function Overflowing cond = cond[3 .. 1] == 0b011
