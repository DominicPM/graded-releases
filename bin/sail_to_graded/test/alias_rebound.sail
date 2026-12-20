/* A variable given the value of another that is then assigned again keeps
   the earlier value as a variable of its own, as the model's
   AArch32_ReportDataAbort keeps the syndrome of an instruction cache
   maintenance fault (SavedSyndrome). */

register Split : bits(8)

val Encode : unit -> bits(5)

function Encode () = Split[4 .. 0]

val Status : unit -> bits(8)

function Status () = Split

val SavedSyndrome : (bits(8), bool) -> (bits(8), bits(8))

function SavedSyndrome (x, flag) = {
    syndrome : bits(8) = Status();
    saved : bits(8) = undefined;
    if flag then {
        saved = syndrome;
        (syndrome[4 .. 4] @ syndrome[3 .. 0]) = Encode()
    } else {
        saved = x
    };
    (saved, syndrome)
}
