val CheckedByte : int -> bits(8)
function CheckedByte(n) = {
    let byte : bits(8) = get_slice_int(8, n, 0);
    assert(unsigned(byte) == n, concat_str("Byte overflow: ", dec_str(n)));
    byte
}

let Checked : bits(8) = CheckedByte(42)
let CheckedAgain : bits(8) = CheckedByte(unsigned(Checked))
let Overflow : bits(8) = CheckedByte(256)
let Negative : bits(8) = CheckedByte(-1)

function checked_zeros(n : int) -> bits(5) = {
    assert(n == 0, "nonzero argument");
    sail_zeros(8 - 3)
}

let Zero : bits(5) = checked_zeros(0)

function checked_ones(valid : bool) -> bits(5) = {
    assert(valid, "invalid width request");
    sail_ones(5)
}

let AllOnes : bits(5) = checked_ones(true)

function checked_mask(byte : bits(8), remaining : int) -> bits(8) = {
    assert(remaining >= 0, "negative limit");
    let nibble = byte[3 .. 0];
    if (nibble == 0b0101) & (remaining == 1) then {
        sail_zero_extend(nibble & not_vec(0b1000), 8)
    } else sail_zeros(8)
}

let Masked : bits(8) = checked_mask(0xB5, 1)

bitfield InitialByte : bits(8) = {
    split_digits : (7 .. 6 @ 2 .. 1)
}

function checked_field(word : bits(8), valid : bool) -> bits(4) = {
    assert(valid, "invalid initial byte");
    let fields = Mk_InitialByte(word);
    fields[split_digits]
}

let SplitDigits : bits(4) = checked_field(0xA6, true)

function checked_or_mask(use_mask : bool, mask : bits(8), n : int) -> bits(8) =
    if use_mask then mask | 0x20 else CheckedByte(n)

let IndependentValue : bits(8) = checked_or_mask(false, 0x10, 42)
let MaskDependentValue : bits(8) = checked_or_mask(true, 0x10, 42)

enum InitTag = { InitDefault, InitChecked }

struct InitRecord = { payload : bits(8), tag : InitTag }

union InitResult = { InitReady : InitRecord, InitEmpty : unit }

function initialize_record(tag : InitTag, n : int) -> InitResult =
    match tag {
        InitDefault => InitEmpty(),
        InitChecked => InitReady(struct { payload = CheckedByte(n), tag = tag }),
    }

let InitSeed : int = 42
let Ready : InitResult = initialize_record(InitChecked, InitSeed)
let Empty : InitResult = initialize_record(InitDefault, 256)
let Rejected : InitResult = initialize_record(InitChecked, 256)
