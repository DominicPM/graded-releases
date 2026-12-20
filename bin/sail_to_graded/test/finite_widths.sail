/* Each branch has its own word width. Known-width callers go directly to
   the specialised definition. */
val ExtractPage : forall 'n, 'n in {32, 64}. bits('n) -> bits(if 'n == 32 then 22 else 44)
function ExtractPage(pte) =
    if sizeof('n) == 32 then pte[31 .. 10] else pte[53 .. 10]

function Page32(pte : bits(32)) -> bits(22) = ExtractPage(pte)
function Page64(pte : bits(64)) -> bits(44) = ExtractPage(pte)

/* A constrained alias uses different word carriers at its two indices. */
type PageResult('n : Int), 'n in {32, 64} = (bits(if 'n == 32 then 22 else 44), bool)

struct PageRecord = { value : PageResult(32) }

function MakePageRecord(pte : bits(32)) -> PageRecord =
    struct { value = (ExtractPage(pte), true) }

/* Specializing the measured wrapper also specializes its recursive
   implementation. The steps still update the register. */
register Steps : nat
val WalkPage : forall 'n, 'n in {32, 64}. (bits('n), nat) -> bits(if 'n == 32 then 22 else 44)
function WalkPage(pte, level) = {
    if level == 0 then ExtractPage(pte) else {
        let 'count = min_int(level, 8);
        Steps = Steps + unsigned(pte[count - 1 .. 0]);
        WalkPage(pte, level - 1)
    }
}
termination_measure WalkPage(_, level) = level

val Sample : forall 'n, 'n in {32, 64}. (int('n), nat) -> nat
function Sample(n, count) = if n == 32 then count + 1 else count + 2

function NextStep() -> nat = {
    Steps = Steps + 1;
    Steps
}

val DynamicSample : forall 'n, 'n in {32, 64}. int('n) -> nat
function DynamicSample(width) = Sample(width, NextStep())

/* The callee takes only a word. Its width can be selected using the
   caller's immutable numeric witness in scope. */
val PageKind : forall 'n, 'n in {32, 64}. bits('n) -> bit
function PageKind(pte) = if sizeof('n) == 32 then pte[13] else pte[56]

function DynamicPageKind(width : range(32, 64), pte : bits(64)) -> bit = {
    if width == 32 | width == 64 then {
        let 'width = width;
        let payload : bits('width) = pte[width - 1 .. 0];
        PageKind(payload)
    } else bitzero
}

/* A branch's effects occur once before its result is widened to the
   word carrier shared with the other branches. */
function MarkShortPage(pte : bits(32)) -> (nat, bits(32)) = {
    Steps = Steps + 1;
    (Steps, pte)
}

function MarkLongPage(pte : bits(64)) -> (nat, bits(64)) = {
    Steps = Steps + 2;
    (Steps, pte)
}

function MarkPage(width : range(32, 64), pte : bits(64)) -> (nat, bits(64)) = {
    let 'width = width;
    let payload : bits('width) = pte[width - 1 .. 0];
    let (steps, entry) : (nat, bits('width)) =
        if width == 32 then MarkShortPage(payload)
        else if width == 64 then MarkLongPage(payload)
        else (0, sail_zeros(width));
    (steps, ZeroExtend(entry, 64))
}

/* At width zero the guard always fails. No zero-width word is evaluated,
   even though it occurs in the checked continuation. */
val CheckedWord : forall 'width 'offset, 'width in {0, 8} & 'offset >= 0.
  (int('width), int('offset)) -> unit
function CheckedWord(width, offset) = {
    var result : int = undefined;
    foreach (i from 0 to offset) {
        assert(constraint('loop_i <= 'loop_i + 'width - 1 | not('loop_i >= 0)));
        let payload : bits('width) = sail_zeros(width);
        result = signed(payload);
        Steps = Steps + abs_int(result)
    };
    ()
}
