val ModelSlice : forall 'hi 'lo, 'lo <= 'hi. (int, int('hi), int('lo)) -> bits('hi - 'lo + 1)
function ModelSlice (i, hi, lo) = get_slice_int(hi - lo + 1, i, lo)

val UInt0 = pure { lem: "vendor_uint", _: "vendor_uint" } : forall 'n. bits('n) -> {'m, 0 <= 'm < 2 ^ 'n. int('m)}
val UnsafeCaller : (bits(8), int) -> bits(8)
function UnsafeCaller (word, n) = { assert(n == 8); ModelSlice(UInt0(word), n - 1, 0) }
