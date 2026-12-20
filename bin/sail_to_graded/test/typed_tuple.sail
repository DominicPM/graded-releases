/* Typed local words used in different tuple positions retain their widths. */
val TypedTuple : bool -> (bits(6), bits(8))
function TypedTuple flag = {
    if flag then {
        let left : bits(6) = Zeros(6);
        let right : bits(8) = Ones(8);
        (left, right)
    } else {
        let left : bits(6) = Ones(6);
        let right : bits(8) = Zeros(8);
        (left, right)
    }
}

register LeftInput : bits(8)
register RightInput : bits(8)

function SameExtendedParts(flag : bool) -> bool = {
    let (left, right) = if flag then {
        (ZeroExtend(LeftInput, 16), ZeroExtend(RightInput, 16))
    } else {
        (ZeroExtend(RightInput, 16), ZeroExtend(LeftInput, 16))
    };
    UInt(left) == UInt(right)
}

function IsClearPart(flag : bool) -> bool = {
    let __part = if flag then LeftInput[7 .. 4] else RightInput[3 .. 0];
    UInt(__part) == 0
}

function SelectedSize(selector : bits(2)) -> bool = {
    let size : int = match selector {
        0b00 => { LeftInput = 0x00; 16 },
        0b01 => 32,
        _ => 64
    };
    match size {
        16 => true,
        64 => true,
        _ => false
    }
}
