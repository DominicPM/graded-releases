/* Overloads: the variants F__N that Sail makes of ASL's overloads of F.
   F keeps its name; a variant that only adds parameters is named with
   them, as FPAdd__1 with fpexc; one that only drops some is named
   without them, as ELR_read__1 without el; one whose parameters differ
   otherwise is named with their types, as IsAsyncAbort__1 of a
   FaultRecord; and the only variant of a missing F is F. */

struct Record = {
  code : bits(8)
}

val Add__1 : (bits(8), bits(8), bool) -> bits(8)

function Add__1 (x, y, fpexc) = if fpexc then x + y else x

val Add : (bits(8), bits(8)) -> bits(8)

function Add (x, y) = Add__1(x, y, true)

val Level_read : bits(2) -> bits(8)

function Level_read el = ZeroExtend(el, 8)

val Level_read__1 : unit -> bits(8)

function Level_read__1 () = Level_read(0b01)

val IsZeroCode : bits(8) -> bool

function IsZeroCode code = code == 0x00

val IsZeroCode__1 : Record -> bool

function IsZeroCode__1 record = IsZeroCode(record.code)

val Lonely__1 : bits(8) -> bits(8)

function Lonely__1 x = x

/* A curated name names a variant alone, as SCTLR_read__1 is
   read_current_sctlr, and a type is named by its Graded name, as the
   AArch32 SCTLR_Type is aarch32_sctlr. */

struct SCTLRType = {
  bits64 : bits(64)
}

struct SCTLR_Type = {
  bits32 : bits(32)
}

register SCTLR_EL1 : SCTLRType

register SCTLR : SCTLR_Type

val SCTLR_read : bits(2) -> SCTLRType

function SCTLR_read regime = SCTLR_EL1

val SCTLR_read__1 : unit -> SCTLRType

function SCTLR_read__1 () = SCTLR_read(0b01)

val SCTLR_read__2 : unit -> SCTLR_Type

function SCTLR_read__2 () = SCTLR
