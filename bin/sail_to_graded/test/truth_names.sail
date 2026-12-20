/* Names of computed truth values, after the conditional-select execute
   function: a test of a function whose own name a definition has is
   named after its last words, [holds], so that it hides no parameter, and
   a test of a register after the register's last words, keeping the
   preposition, [in_flight]; constants used once are written where they
   are used, and a digit that a test chooses, written with Bit, is the
   test itself. A test computed after an earlier one whose value is no
   longer used takes the earlier one's name again, as the register masks
   of __get_FPCR do. */

register Flags : bits(4)

register SampleInFlight : bool

register SampleEvents : bits(8)

val ConditionHolds : bits(4) -> bool

function ConditionHolds condition = Flags == condition

val Report : (bool, bool) -> unit

function Report (conditional, taken) = {
    SampleEvents[6] = Bit(if conditional & not_bool(taken) then 0b1 else 0b0)
}

val Select : bits(4) -> unit

function Select condition = {
    taken : bool = false;
    if ConditionHolds(condition) then {
        taken = true
    };
    if SampleInFlight then {
        let conditional : bool = true;
        Report(conditional, taken)
    }
}

register Control : bits(8)

val Trapping : bits(8) -> bool

function Trapping mask = (Control & mask) != 0x00

val MaskControl : unit -> unit

function MaskControl () = {
    tmp : bits(8) = Control;
    if not_bool(Trapping(0x01)) then {
        tmp = tmp & 0xFE
    };
    if not_bool(Trapping(0x02)) then {
        tmp = tmp & 0xFD
    };
    if not_bool(Trapping(0x04)) then {
        tmp = tmp & 0xFB
    };
    Control = tmp
}
