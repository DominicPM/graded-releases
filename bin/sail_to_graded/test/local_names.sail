/* Local names: a parameter, a variable or an unnamed result whose name a
   definition has keeps it unless a use of that definition lies in its
   scope, and is otherwise followed by _value; so is a keyword. The
   components of a tuple of Sail's temporaries are named after the
   variables they are given to, whether a value or a computation gives the
   tuple (LowNibble), and a word split into variables by slices after
   those variables in order (SplitStatus). */

register EDSCR : bits(32)

val Level : unit -> int

function Level() = 3

val Shift : (bits(8), bits(8)) -> bits(8)

function Shift (data, amount) = data + amount

val ShiftBy : (bits(8), bits(8)) -> bits(8)

function ShiftBy (value, shift) = value + shift

/* Normalisation must not identify distinct, simultaneously used binders. */
function DistinctOperands(rs1 : int, _rs1 : int) -> int = rs1 - _rs1
function DistinctFields(n : int, N : int, n_field : int) -> int = n - N - n_field
function NestedOperands(rs1 : int, _rs1 : int) -> int = {
    let rs1 = rs1 + 1;
    rs1 - _rs1
}

val ShiftTwice : (bits(8), bits(8)) -> bits(8)

function ShiftTwice (value, level) = if Level() == 3 then Shift(Shift(value, level), level) else value

val StepStatus : unit -> unit

function StepStatus() = {
    let status : bits(32) = EDSCR;
    EDSCR = status + 0x00000001
}

val CountStatus : unit -> unit

function CountStatus() = EDSCR = EDSCR + 0x00000001

val Halves : bits(8) -> (bits(4), bits(4))

function Halves x = (x[7 .. 4], x[3 .. 0])

val HighHalf : (bits(8), bool) -> bits(4)

function HighHalf (x, wanted) = {
    high : bits(4) = 0x0;
    if wanted then {
        let (__tup_0 : bits(4), _) = Halves(x) in
          {
              high = __tup_0
          }
    };
    high
}

val ReadHalves : unit -> (bits(4), bits(4))

function ReadHalves() = (EDSCR[3 .. 0], EDSCR[7 .. 4])

val LowNibble : unit -> bits(4)

function LowNibble() = {
    low : bits(4) = 0x0;
    let (__tup_0 : bits(4), _) = ReadHalves() in
      {
          low = __tup_0
      };
    xor_vec(low, 0x1)
}

val ReadStatus : unit -> (bool, bits(5))

function ReadStatus () = (EDSCR[0] == bitone, EDSCR[5 .. 1])

val SplitStatus : unit -> bits(4)

function SplitStatus () = {
    valid : bool = false;
    high : bits(1) = 0b0;
    low : bits(4) = 0x0;
    (valid, (high @ low)) = ReadStatus();
    if valid & high == 0b1 then low else 0x0
}
