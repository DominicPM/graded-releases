/* A tuple assigned to variables and slices of variables: the component
   stored in a slice is named after the variable and the bit positions, as in
   the model's AArch64_FaultSyndrome (SplitSyndrome); and a component assigned
   to a variable whose width another variable pins takes a name that hides no
   pinned variable, as in the model's FetchDescriptor (FetchWord). */

val Syndromes : bits(8) -> (bits(24), bits(11))

function Syndromes x = (ZeroExtend(x, 24), ZeroExtend(x, 11))

val SplitSyndrome : bits(8) -> (bits(25), bits(24))

function SplitSyndrome x = {
    iss : bits(25) = Zeros(25);
    iss2 : bits(24) = Zeros(24);
    (iss2, iss[24 .. 14]) = Syndromes(x);
    (iss, iss2)
}

val ReadWords : forall 'S, 'S >= 0. (bits(64), int('S)) -> (bool, bits(8 * 'S))

function ReadWords (address, size) = (address == Zeros(64), Zeros(8 * size))

val FetchWord : forall 'N, 'N in {32, 64, 128}. (bits(64), int('N)) -> (bool, bits('N))

function FetchWord (address, N) = {
    word : bits('N) = Zeros(N);
    failed : bool = false;
    (failed, word) = ReadWords(address, ediv_nat(N, 8));
    if failed then {
        word = Ones(N)
    };
    return((failed, word))
}

val Probe : bits(8) -> (bool, bits(8))

function Probe x = (x == Zeros(8), x)

val PlaceByte : forall 'i, 0 <= 'i & 'i <= 7. (bits(8), int('i)) -> bits(64)

function PlaceByte (x, i) = {
    block : bits(64) = Zeros(64);
    found : bool = false;
    (found, block[8 * i + 7 .. 8 * i]) = Probe(x);
    block
}

register Enabled : bool
register Output : bits(8)

function CheckedPair(x : bits(8)) -> (bits(8), bool) = (x, Enabled)

/* The rewritten tuple's first component is passed to a function, without
   any intermediate assignment naming that component. */
function EmitComplement(x : bits(8)) -> unit = {
    let (__tup_0, __tup_1) = CheckedPair(x);
    if __tup_1 then Output = not_vec(__tup_0)
}

/* A single product argument stays a product. Its refined integer
   component has the product's integer representation. */
val DecodePair : forall 'n, 'n > 0. ((int('n), bits(8))) -> bool
function DecodePair (width, value) = width <= unsigned(value)

function UsePair(n : int, value : bits(8)) -> bool =
    if n > 0 then DecodePair((n, value)) else false

register PairSource : bits(16)

val ObservePart : forall 'n, 'n > 0. bits('n) -> unit
function ObservePart(value) = Enabled = IsZero(value)

/* Neither generic consumer fixes the result width of its slice. */
function ObserveHalves() -> unit = {
    let value = PairSource;
    let (high : bits(8), low : bits(8)) = (value[15 .. 8], value[7 .. 0]);
    ObservePart(high);
    ObservePart(low)
}
