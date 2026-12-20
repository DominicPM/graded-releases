/* The standard mappings are retained when a model needs them. */
$include <hex_bits.sail>

function DecodeCsr(text : string) -> bits(12) = hex_bits_12_backwards(text)
function CanDecodeCsr(text : string) -> bool = hex_bits_12_backwards_matches(text)
