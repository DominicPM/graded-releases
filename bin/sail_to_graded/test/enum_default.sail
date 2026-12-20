/* A default after every enum constructor is unreachable, but a default in
   an incomplete match remains observable. */
enum Shade = {Red, Green, Blue}
register Counter : int

val ShadeIndex : Shade -> int
function ShadeIndex x = match x { Blue => 2, Red => 0, Green => 1 }

val Complete : Shade -> int
function Complete x = match x { Red => 1, Green => 2, Blue => 3, _ => 4 }

val CompleteEffect : Shade -> int
function CompleteEffect x = match x {
  Red => 1, Green => 2, Blue => 3, _ => { Counter = 1; 4 }
}

val PartialEffect : Shade -> int
function PartialEffect x = match x { Red => 1, _ => { Counter = 2; 4 } }

val Guarded : (Shade, bool) -> int
function Guarded (x, b) = match x {
  Red if b => 1, Green => 2, Blue => 3, _ => { Counter = 3; 4 }
}

union Coating = {Paint : (Shade, int), Bare : unit}

val CompletePayload : Coating -> int
function CompletePayload x = match x {
  Paint(Red, 0) => 0,
  Paint(Red, _) => 1,
  Paint(Green, _) => 2,
  Paint(Blue, _) => 3,
  Bare() => 4,
  _ => { Counter = 4; 5 }
}

val PartialPayload : Coating -> int
function PartialPayload x = match x {
  Paint(Red, _) => 1,
  Paint(Green, _) => 2,
  Bare() => 4,
  _ => { Counter = 5; 5 }
}

mapping shade_code : bits(2) <-> Shade = {
  0b00 <-> Red,
  0b01 <-> Green,
  0b10 <-> Blue,
  0b11 <-> Blue,
}

function shade_list_is_empty(xs : list(Shade)) -> bool = xs == [||]

function shade_list_is_nonempty(xs : list(Shade)) -> bool = [||] != xs

mapping flag_pair : (bool, bool) <-> string = {
  (false, false) <-> "none",
  (false, true) <-> "right",
  (true, false) <-> "left",
  (true, true) <-> "both",
}

function equal_optional_bytes(left : option(bits(8)), right : option(bits(8))) -> bool =
  left == right
