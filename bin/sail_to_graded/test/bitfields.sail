/* Bitfields: a register type with single-bit and multi-bit fields, as the
   model's SCRType and SCTLRType are, read and written through a register
   and through a local copy. */

/* Configuration-sized registers retain bounds expressed through aliases. */
type register_width : Int = 64
type register_bits = bits(register_width)
bitfield WideStatus : register_bits = {
    top : register_width - 1 .. register_width - 2,
    rest : register_width - 3 .. 0
}
function ReadTop(value : WideStatus) -> bits(2) = value[top]

bitfield SCRType : bits(64) = {
    NS : 0,
    IRQ : 1,
    FIQ : 2,
    EA : 3,
    RW : 10,
    TWE : 13,
    NSE : 62
}

bitfield TCRType : bits(64) = {
    T0SZ : 5 .. 0,
    TG0 : 15 .. 14,
    IPS : 34 .. 32
}

register SCR_EL3 : SCRType

register TCR_EL1 : TCRType

val IsNonSecure : unit -> bool

function IsNonSecure () = SCR_EL3[NS] == 0b1

val Granule : unit -> bits(2)

function Granule () = TCR_EL1[TG0]

val SetRoutingToEL3 : unit -> unit

function SetRoutingToEL3 () = {
    SCR_EL3[IRQ] = 0b1;
    SCR_EL3[FIQ] = 0b1
}

val InputSize : TCRType -> int

function InputSize tcr = 64 - UInt(tcr[T0SZ])

val MakeTCR : bits(64) -> TCRType

function MakeTCR value = Mk_TCRType(value)

val WithGranule : (TCRType, bits(2)) -> TCRType

function WithGranule (tcr, granule) = _update_TCRType_TG0(tcr, granule)

/* A noncontiguous field retains its source ordering on reads and writes. */
bitfield SplitType : bits(64) = {
    ordinary : 0,
    split : (15 .. 10 @ 26 .. 25)
}

val ReadSplit : SplitType -> bits(8)
function ReadSplit(value) = value[split]

register SPLIT_REG : SplitType

val ReadSplitRegister : unit -> bits(8)
function ReadSplitRegister() = SPLIT_REG[split]

/* Adjacent concatenated ranges still have a contiguous representation. */
bitfield AdjacentType : bits(32) = {
    adjacent : (15 .. 10 @ 9 .. 0)
}

val ReadAdjacent : AdjacentType -> bits(16)
function ReadAdjacent(value) = value[adjacent]

val WriteSplit : (SplitType, bits(8)) -> SplitType
function WriteSplit(value, field) = _update_SplitType_split(value, field)

/* A later overlapping slice writes after an earlier one, just as in Sail. */
bitfield OverlapType : bits(8) = { overlap : (5 .. 2 @ 3 .. 0) }
val ReadOverlap : OverlapType -> bits(8)
function ReadOverlap(value) = value[overlap]
val WriteOverlap : (OverlapType, bits(8)) -> OverlapType
function WriteOverlap(value, field) = _update_OverlapType_overlap(value, field)

/* Owners whose names share a prefix must not acquire one another's fields. */
bitfield PrefixType : bits(8) = { top : 7 }
bitfield PrefixType_Child : bits(8) = { low : 1 .. 0 }
val ReadPrefixChild : PrefixType_Child -> bits(2)
function ReadPrefixChild(value) = value[low]

val WriteSplitRegister : bits(8) -> unit
function WriteSplitRegister(field) = { SPLIT_REG[split] = field }
