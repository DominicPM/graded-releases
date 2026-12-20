val ModelSlice : forall 'hi 'lo, 'lo <= 'hi. (int, int('hi), int('lo)) -> bits('hi - 'lo + 1)
function ModelSlice (i, hi, lo) = get_slice_int(hi - lo + 1, i, lo)

val UInt0 : bits(8) -> int
function UInt0 word = 0
val UnsafeCaller : (bits(8), int) -> bits(8)
function UnsafeCaller (word, n) = { assert(n == 8); ModelSlice(UInt0(word), n - 1, 0) }
