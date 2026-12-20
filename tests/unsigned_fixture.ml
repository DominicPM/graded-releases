let source = {|theory UserUnsigned where
import Arithmetic.Natural.Addition
import Arithmetic.Natural.Division
open import Arithmetic.Natural.Basic
open import Data.Word.Type
open import Language.Extraction.BitVector
open import Language.Extraction.Mappings.Word
open import Sets.Finite.Dimension

/// The five-bit source words form an unsigned view at their proved dimension.
lemma word_5_representation:
  shows unsigned_representation 5 (unsigned : word 5 → ℕ) (from_natural : ℕ → word 5)
using word_representation[where α = 5]
by simp

/// A nominal user carrier for five-bit channel identifiers.
data channel = Store (word 5)

/// The source projection transports the backing word's actual unsigned value.
fun channel_index : channel → ℕ where
  channel_index (Store value) = unsigned value

/// The source abstraction constructs a channel from a normalized backing word.
def restore_channel : ℕ → channel where
  restore_channel number = Store (from_natural number)

/// Range and both round trips hold for the actual user datatype.
lemma channel_representation:
  shows unsigned_representation 5 channel_index restore_channel
proof -
  have positive: (5 : ℕ) ≠ Zero
    by (rule representation_width_nonzero[OF word_5_representation])
  have ranged: channel_index value < 2 ^ 5 for value : channel
    by (cases value; simp only: channel_index.simps; rule representation_range[OF word_5_representation])
  have encoded: channel_index (restore_channel number) = normalise 5 number for number
    by (simp only: restore_channel.def channel_index.simps; rule representation_encode_decode[OF word_5_representation])
  have restored: restore_channel (channel_index value) = value for value : channel
    by (cases value; simp only: channel_index.simps restore_channel.def from_natural_unsigned)
  show ?thesis
    using positive ranged encoded restored
    by (auto simp only: unsigned_representation.def)
qed

/// The actual arithmetic model checks the transported unsigned view.
lemma channel_natural_representation:
  shows natural_representation Prelude.Addition.plus_nat.add powers_of_two (mod)
    5 channel_index restore_channel
using channel_representation
by (rule unsigned_natural_representation)

/// Channel identifiers use explicit low-bit normalization in either backend.
native_mapping channel_storage : channel where
  unsigned_bitvector 5
  encode (channel_index)
  decode (restore_channel)
  model natural_arithmetic_model
  certificate channel_natural_representation
  target rust unsigned 32
  target ocaml unsigned 32

/// Preserve the actual nominal user value.
def echo : channel → channel where
  echo value = value

/// An ordinary user alias keeps the same nominal carrier.
def echoed : channel → channel where
  echoed = echo
|}
let load foundation = Library_fixture.load_text foundation "UserUnsigned" source
