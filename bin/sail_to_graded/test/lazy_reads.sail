/* Each conditional register read is kept in its lazy Boolean branch. */
register Trigger : bool
register Value : bool

val LazyAnd : bool -> bool
function LazyAnd first = first & Value

val LazyOr : bool -> bool
function LazyOr first = first | Value

val RepeatedRead : unit -> bool
function RepeatedRead () = Value & Value

val NestedRead : unit -> bool
function NestedRead () = Trigger & (Value | Trigger)

val NotLazy : bool -> bool
function NotLazy first = not_bool(first & Value)

register Counter : int
val Effect : unit -> bool
function Effect () = { Counter = Counter + 1; Value }
val LazyEffect : bool -> bool
function LazyEffect first = first & Effect()

/* A source-defined no-op still evaluates its register argument. */
val ObserveBits : bits(8) -> unit
function ObserveBits bits_value = ()
register SampleBits : bits(8)
val DiagnosticReads : unit -> bits(8)
function DiagnosticReads () = { ObserveBits(SampleBits); SampleBits }

/* Two field assignments are two ordered reads and writes. */
struct Status = { A : bits(1), B : bits(1) }
register StatusReg : Status
val WriteBoth : (bits(1), bits(1)) -> unit
function WriteBoth (a, b) = { StatusReg.A = a; StatusReg.B = b }
