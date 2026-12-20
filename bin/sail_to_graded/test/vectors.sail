/* Vectors of entries other than digits: a register file read and written
   by index, as the model's general-purpose registers are, and an entry
   read only once a test's first operand holds, as PMUCountValue reads
   PMEVTYPER_EL0[n]. */

register Counters : vector(4, bits(32))

val CounterRead : forall 'n, 0 <= 'n < 4. int('n) -> bits(32)

function CounterRead n = Counters[n]

val CounterSum : forall 'm 'n, 0 <= 'm < 4 & 0 <= 'n < 4. (int('m), int('n)) -> bits(32)

function CounterSum (m, n) = {
    let total = Counters[m] + Counters[n];
    total
}

val CounterWrite : forall 'n, 0 <= 'n < 4. (int('n), bits(32)) -> unit

function CounterWrite (n, value) = {
    Counters[n] = value
}

val Pick : (vector(2, bits(8)), bool) -> bits(8)

function Pick (pair, high) = if high then pair[1] else pair[0]

/* The checked index is a numeric range rather than a singleton. */
function Lookup(key : bits(2), entries : vector(4, bits(8))) -> bits(8) =
    entries[3 - unsigned(key)]

/* The intermediate read is a vector, so its unreachable padding is an
   empty list. The following read still indexes its word elements. */
function LookupNested(row : range(0, 1), column : range(0, 2), table : vector(2, vector(3, bits(8)))) -> bits(8) =
    table[row][column]

register Enabled : bool

register Odd : bool

val CounterOdd : forall 'n, 0 <= 'n < 4. int('n) -> unit

function CounterOdd n = {
    Odd = Enabled & [Counters[n][0]] == 0b1
}

/* Vector literals keep their written decreasing order as lists, including
   the singleton case, which is distinct from a one-digit word. */
val EmptyVector : unit -> vector(0, int)
function EmptyVector () = []

val SingletonVector : unit -> vector(1, int)
function SingletonVector () = [7]

val PairVector : unit -> vector(2, int)
function PairVector () = [7, 9]

register Counter : int
val Advance : unit -> int
function Advance () = { Counter = Counter + 1; Counter }

val EffectfulVector : unit -> vector(2, int)
function EffectfulVector () = [Advance(), Advance()]

val BuildBits : (bit, bit) -> bits(2)
function BuildBits (a, b) = [a, b]

function Fill forall 'n, 'n >= 0. (count : int('n), entry : bits(8)) -> vector('n, bits(8)) =
    vector_init(count, entry)

val FillFromRegister : unit -> vector(3, int)
function FillFromRegister () = vector_init(Advance())

register Cached : vector(2, option(bits(8))) = vector_init(None())

function ReadCached(index : {0, 1}) -> bits(8) = {
    let value : bits(8) = match Cached[index] {
        None() => 0x00,
        Some(cached) => cached
    };
    value
}

function EntryCount forall 'n ('a : Type), 'n >= 0. (entries : vector('n, 'a)) -> nat =
    length(entries)

function StoreLow(value : bits(64), count : range(1, 64)) -> unit = {
    let entries = vector_init(2, Zeros(count));
    let updated = vector_update(entries, 1, value[count - 1 .. 0]);
    Counter = unsigned(updated[1]);
}
