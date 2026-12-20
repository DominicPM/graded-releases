/* Record fields assigned from a tuple: the components of a tuple of Sail's
   temporaries are named after the fields that they are stored in, as in the
   model's AArch64_AbortSyndrome (ReportPair). */

struct Report = {
    first : bits(25),
    second : bits(24),
    valid : bool
}

val Halves : bits(8) -> (bits(25), bits(24))

function Halves x = (ZeroExtend(x, 25), ZeroExtend(x, 24))

val ReportPair : bits(8) -> Report

function ReportPair x = {
    var record : Report = struct { first = Zeros(25), second = Zeros(24), valid = false };
    (record.first, record.second) = Halves(x);
    record
}

/* Returning one component directly can leave its compiler name in Sail. */
function FirstHalf (x : bits(8)) -> bits(25) = {
    let (__tup_0, _) = Halves(x);
    __tup_0
}
