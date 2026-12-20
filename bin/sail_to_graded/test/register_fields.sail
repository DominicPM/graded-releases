/* A field of a register value that Sail names, after the system register
   accessors: __HCR_EL2_TGE is a variable hcr_el2_tge of its own, read at
   entry, so that a later read of HCR_EL2 and the AArch32 HCR's TGE stay
   apart from it. */

struct HCR_EL2_Type = {
  TGE : bits(1),
  E2H : bits(1)
}

struct HCR_Type = {
  TGE : bits(1)
}

register HCR_EL2 : HCR_EL2_Type

register _HCR : HCR_Type

val HCR_read : unit -> HCR_Type

function HCR_read () = _HCR

val Enabled : unit -> bool

function Enabled () = {
    _HCR = _HCR;
    true
}

val Access : unit -> int

function Access () = {
    let __HCR_EL2_TGE : bits(1) = HCR_EL2.TGE;
    let __HCR_TGE : bits(1) = HCR_read().TGE;
    if Enabled() & HCR_EL2.E2H == 0b1 then {
        if __HCR_EL2_TGE == 0b1 then 1 else 2
    } else if __HCR_TGE == 0b1 then 3 else 4
}
