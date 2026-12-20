/* Each probe writes state. A miss continues from the modified state, and a
   successful probe leaves the remaining alternatives unevaluated. */

register probe_count : bits(8)

function find_instruction(key : bits(8), opcode : bits(8)) -> option(bits(8)) = {
  probe_count = add_bits(probe_count, 0x01);
  if key == opcode then Some(probe_count) else None()
}

function find_alternative(key : bits(8), opcode : bits(8)) -> option(bits(8)) = {
  probe_count = add_bits(probe_count, 0x02);
  assert (key != 0xee);
  if key == opcode then Some(probe_count) else None()
}

function decode(key : bits(8)) -> bits(8) =
  match find_instruction(key, 0x01) {
    Some(result) => result,
    None() => match find_alternative(key, 0x02) {
      Some(result) => result,
      None() => match find_instruction(key, 0x03) {
        Some(result) => result,
        None() => match find_instruction(key, 0x04) {
          Some(result) => result,
          None() => 0xff
        }
      }
    }
  }

function decode_entry(key : bits(8)) -> bits(8) = decode(key)
