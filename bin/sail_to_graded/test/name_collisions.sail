/* Names planned over the whole model: constructors that another type's
   constructor, a library constructor or a leading digit would make
   ambiguous are preceded by their type's name, and so are all their
   siblings; a field that another record's field, a type or a library name
   has is preceded by its record's name; a function that only its AArch64_
   prefix tells apart keeps the prefix; and Sail's option is the library's
   maybe. */

enum SecurityState = {SS_NonSecure, SS_Secure}

enum PASpace = {PAS_NonSecure, PAS_Secure}

enum GPTRange = {GPTRange_4KB, GPTRange_16KB}

enum Constraint = {Constraint_TRUE, Constraint_FALSE, Constraint_UNKNOWN}

enum Regime = {Regime_EL10, Regime_EL2}

struct AccessDescriptor = {
    write : bool,
    ss : SecurityState
}

/* The first qualified spelling of AccessDescriptor.write is also taken. */
struct AccessDescriptorWrite = {
    permitted : bool
}

function CanWrite(descriptor : AccessDescriptor) -> bool = descriptor.write

struct FaultRecord = {
    write : bool,
    regime : Regime,
    asid : option(bits(16))
}

val AddrTop : bits(64) -> int

function AddrTop address = 55

val AArch64_AddrTop : bits(64) -> int

function AArch64_AddrTop address = 63

val IsSecure : AccessDescriptor -> bool

function IsSecure descriptor = descriptor.ss == SS_Secure

val HasAsid : FaultRecord -> bool

function HasAsid fault = match fault.asid {
    Some(_) => true,
    None() => false
}

struct TLBRecord = {
    context : bits(16)
}
