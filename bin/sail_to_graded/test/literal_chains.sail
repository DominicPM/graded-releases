/* Tests of one variable against literals, as the rewrites leave a match on
   a string, an integer or a word, become a case by literals; a word whose
   width only its context fixes, such as a slice, is ascribed its type. A
   test of a call is made at each test, and stays a conditional. */

val RegisterIndex : string -> int

function RegisterIndex name = match name {
  "x0" => 0,
  "x1" => 1,
  "sp" => 31,
  _ => 32
}

val Size : bits(2) -> int

function Size w = match w {
  0b00 => 8,
  0b01 => 16,
  0b10 => 32,
  0b11 => 64
}

val Selected : bits(4) -> int

function Selected cond = match cond[3 .. 1] {
  0b000 => 1,
  0b001 => 2,
  _ => 3
}

val Offset : int -> int

function Offset n = match n {
  -1 => 2,
  0 => 3,
  4 => 5,
  _ => 7
}

val Successor : int -> int

function Successor n = n + 1

val Called : int -> bool

function Called n = if Successor(n) == 1 then true else if Successor(n) == 2 then false else true

/* A dense numeric match keeps the same default for a hole, a negative
   index and an index beyond the table. */
function DenseSignedLookup(n : int) -> int = match n {
  0 => 15, 1 => 14, 2 => 13, 3 => 12,
  4 => 11, 5 => 10, 6 => 9, 7 => 8,
  8 => 7, 9 => 6, 10 => 5, 11 => 4,
  12 => 3, 13 => 2, 14 => 1, 20 => 0,
  _ => -1
}

function DenseWordLookup(w : bits(8), bound : int) -> int = match w {
  0x00 => if 0 <= bound then 0 else -1,
  0x01 => if 1 <= bound then 1 else -1,
  0x02 => if 2 <= bound then 2 else -1,
  0x03 => if 3 <= bound then 3 else -1,
  0x04 => 4, 0x05 => 5, 0x06 => 6, 0x07 => 7,
  0x08 => 8, 0x09 => 9, 0x0a => 10, 0x0b => 11,
  0x0c => 12, 0x0d => 13, 0x0e => 14, 0x1f => bound,
  _ => -1
}

register LastCandidate : int

function RecordCandidate(candidate : int, opcode : int) -> bool = {
  LastCandidate = candidate;
  candidate == opcode
}

/* Each failed test records an effect before the next test runs. */
function OrderedTest(opcode : int, ordered_test_fallback_1 : int) -> int =
  if RecordCandidate(1, opcode) then 1
  else if RecordCandidate(2, opcode) then 2
  else if RecordCandidate(3, opcode) then 3
  else if RecordCandidate(4, opcode) then 4
  else if RecordCandidate(5, opcode) then 5
  else if RecordCandidate(6, opcode) then 6
  else if RecordCandidate(7, opcode) then 7
  else if RecordCandidate(8, opcode) then 8
  else if RecordCandidate(9, opcode) then 9
  else if RecordCandidate(10, opcode) then 10
  else if RecordCandidate(11, opcode) then 11
  else if RecordCandidate(12, opcode) then 12
  else if RecordCandidate(13, opcode) then 13
  else if RecordCandidate(14, opcode) then 14
  else if RecordCandidate(15, opcode) then 15
  else if RecordCandidate(16, opcode) then 16
  else if RecordCandidate(17, opcode) then 17
  else ordered_test_fallback_1
