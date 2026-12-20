/* A match on a word with a pattern of wildcard digits, as the ASL's decoding
   of the system operation fields does for the operands that it does not
   test, is a test of the word's digits that holds: the variable that Sail's
   rewrites bind to the whole word has no use, and no name. */

val SystemOperation : (bits(3), bits(4)) -> bool

function SystemOperation (op, crn) = {
    if ((match op {
          [_, _, _] => true,
          _ => false
        }) : bool & (match crn {
          [bitone, _, bitone, bitone] => true,
          _ => false
        }) : bool) then true else false
}

/* A guarded nested pattern causes Sail to name unused constructor fields
   in neighbouring arms. Retain the guard's field, but discard those names. */
union RetirementResult = { Good : unit, Bad : int, Retry : bool }
union RetirementStep = { Execute : (RetirementResult, int), Waiting : bool }
function Retired(step : RetirementStep) -> bool = match step {
    Execute(Good(), _) => true,
    Execute(Retry(wanted), _) if wanted => true,
    _ => false
}

union Address = { Physical : bits(16) }
register next_address : Address = Physical(0x0000)

function AddressOffset(addr : Address) -> bits(8) = {
    let Physical(word) = addr;
    word[7 .. 0]
}

function ReadAddressOffset() -> bits(8) = {
    let Physical(word) = next_address;
    word[7 .. 0]
}

/* Realized mappings match a tuple parameter, so the generated binders have
   no individual scrutinee expressions to take their names from. */
enum AccessMode = { LocalAccess, SharedAccess }

mapping access_mode : (bits(2), bits(1)) <-> AccessMode = {
    (0b00, 0b0) <-> LocalAccess,
    (0b01, 0b1) <-> SharedAccess,
    forwards _ => { assert(false); LocalAccess }
}

union TaggedInstruction = { Encoded : (bits(2), bits(1)), Hint : bits(2) }

mapping tagged_code : TaggedInstruction <-> bits(2) = {
    Encoded(0b00, 0b0) <-> 0b00,
    Hint(0b01) <-> 0b01,
    forwards _ => 0b10
}
