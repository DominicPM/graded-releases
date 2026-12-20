val SendByte = impure { lem: "send_byte" } : bits(8) -> unit
val RememberAddress = impure { lem: "remember_address" } : forall 'n, 0 < 'n <= 8. (bits(8), int('n)) -> unit
val AddressMatches = pure { lem: "address_matches" } : bits(8) -> bool
val UndeclaredEffect = impure { lem: "unselected" } : bits(8) -> unit

function Report(byte : bits(8)) -> unit = SendByte(byte)
function Remember(byte : bits(8)) -> unit = RememberAddress(byte, 4)
function Unselected(byte : bits(8)) -> unit = UndeclaredEffect(byte)

function Matches(byte : bits(8)) -> bool = AddressMatches(byte)
function ReverseAnswer(answer : bool) -> bool = if answer then false else true
function CheckAddress(byte : bits(8), enabled : bool) -> bool =
  if enabled then ReverseAnswer(Matches(byte)) else false

function MatchAddress(byte : bits(8), enabled : bool) -> bool =
  match (enabled, Matches(byte)) {
    (true, true) => true,
    _ => false
  }
