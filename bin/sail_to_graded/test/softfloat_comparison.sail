type single = bits(32)
type half = bits(16)
type flags = bits(5)

val riscv_f32Eq = pure {lem: "softfloat_f32_eq"} : (single, single) -> (flags, bool)
val riscv_f16Lt_quiet = pure {lem: "softfloat_f16_lt_quiet"} : (half, half) -> (flags, bool)
val riscv_f32Lt = pure {lem: "vendor_f32_lt"} : (single, single) -> (flags, bool)
val riscv_f32Le = pure {lem: "softfloat_f32_le"} : (half, half) -> (flags, bool)
val riscv_f16Le_quiet = impure {lem: "softfloat_f16_le_quiet"} : (half, half) -> (flags, bool)

function Compare(x : single, y : single) -> (flags, bool) = riscv_f32Eq(x, y)
function BelowZero(x : half) -> (flags, bool) = riscv_f16Lt_quiet(x, 0x0000)

val CompareByWidth : forall 'n, 'n in {16, 32}. (bits('n), bits('n)) -> (flags, bool)
function CompareByWidth(x, y) =
  if 'n == 16 then riscv_f16Lt_quiet(x, y) else riscv_f32Eq(x, y)

function WrongSymbol(x : single, y : single) -> (flags, bool) = riscv_f32Lt(x, y)
function WrongWidth(x : half, y : half) -> (flags, bool) = riscv_f32Le(x, y)
function HasEffects(x : half, y : half) -> (flags, bool) = riscv_f16Le_quiet(x, y)

// Sail refines the input width in the equal-width branch of NaN unboxing.
val ConditionalWord : forall 'input 'result, 'result > 0 & 'input >= 'result.
  (implicit('result), bits('input), bits('result)) -> bits('result)
function ConditionalWord(width, value, otherwise) =
  if 'input == 'result then value else otherwise
