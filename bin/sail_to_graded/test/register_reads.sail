/* Repeated reads of a register: Sail reads HCR_EL2 once for each field an
   expression uses. A read with only lets and reads of other registers
   since the last read of the same register is that read's value; a write
   between keeps both reads. */

struct HCR_EL2_Type = {
  TGE : bits(1),
  E2H : bits(1)
}

register HCR_EL2 : HCR_EL2_Type

register SCR_EL3 : bits(4)

val Host : unit -> bool

function Host () = (HCR_EL2.E2H @ HCR_EL2.TGE) == 0b11

val HostSecure : unit -> bool

function HostSecure () = {
    let e2h : bits(1) = HCR_EL2.E2H;
    let ns : bits(4) = SCR_EL3;
    let tge : bits(1) = HCR_EL2.TGE;
    (e2h @ ns[0 .. 0] @ tge) == 0b111
}

val Rewritten : unit -> bool

function Rewritten () = {
    let e2h : bits(1) = HCR_EL2.E2H;
    HCR_EL2.TGE = 0b0;
    let tge : bits(1) = HCR_EL2.TGE;
    (e2h @ tge) == 0b11
}
