/* A checked mutable word assignment returns a resized word from each
   stateful branch. Equality with a literal does not infer its width. */
register Flag : bit

val StateBits : bool -> bool
function StateBits choose = {
  var bits_value : bits(2) = 0b00;
  if choose then {
    bits_value = Flag @ 0b1
  } else {
    bits_value = 0b0 @ Flag
  };
  bits_value == 0b11
}

/* An early return inside a branch uses the escaping-result representation. */
val StateBitsEarly : bool -> bool
function StateBitsEarly choose = {
  var bit_value : bits(1) = 0b0;
  if choose then {
    if Flag == 0b0 then return(false);
    bit_value = Flag
  } else {
    bit_value = Flag
  };
  bit_value == 0b1
}

/* The source fixes a resized branch result even when another arm returns. */
val StateBitsEarlyWidth : bool -> bool
function StateBitsEarlyWidth choose = {
  var bits_value : bits(2) = 0b00;
  if choose then {
    if Flag == 0b0 then return(false);
    bits_value = Flag @ 0b1
  } else {
    bits_value = 0b0 @ Flag
  };
  bits_value == 0b11
}

/* The same fixed-width obligation occurs with pure early returns. */
val PureBitsEarlyWidth : (bool, bits(1)) -> bool
function PureBitsEarlyWidth(choose, flag) = {
  var bits_value : bits(2) = 0b00;
  if choose then {
    if flag == 0b0 then return(false);
    bits_value = flag @ 0b1
  } else {
    bits_value = 0b0 @ flag
  };
  bits_value == 0b11
}
