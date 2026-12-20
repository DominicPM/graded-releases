/* The functions form a syntactic cycle, but the call from Later uses
   a constructor whose arm reads a register and does not call Later. */
enum phase = {Initial, Settled, Disabled}
register Enabled : bool

val Later : unit -> bool
val PhaseEnabled : phase -> bool

function PhaseEnabled phase = match phase {
    Initial => Later(),
    Settled => Enabled,
    Disabled => false
}

function Later () = PhaseEnabled(Settled)

/* Static dispatch also preserves the check on Sail's explicit measure. */
val PhaseMeasured : phase -> bool
function PhaseMeasured phase = match phase {
    Initial => PhaseMeasured(Settled),
    Settled => Enabled,
    Disabled => false
}
termination_measure PhaseMeasured phase = if phase == Initial then 1 else 0
