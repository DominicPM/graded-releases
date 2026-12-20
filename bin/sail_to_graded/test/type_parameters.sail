union Payload ('a : Type) = { Present : 'a, Absent : unit }
struct PayloadPair ('a : Type, 'b : Type) = { first : 'a, second : 'b }
type PayloadAlias ('a : Type) = Payload('a)

function HasPayload forall ('a : Type). (value : Payload('a)) -> bool =
  match value { Present(_) => true, Absent() => false }
function FirstPayload forall ('a : Type) ('b : Type). (value : PayloadPair('a, 'b)) -> 'a = value.first
function KeepPayload forall ('a : Type) ('n : Int), 'n > 0.
  (value : 'a, word : bits('n)) -> ('a, bits('n)) = (value, word)
function ConcretePayload(value : int) -> Payload(int) = Present(value)

/* The translated comparison requires an explicit equality dictionary. */
function EqualPayload forall ('a : Type). (left : 'a, right : 'a) -> bool = left == right

val StopWith : forall ('a : Type). string -> 'a
function StopWith(message) = { assert(false, message); exit(()) }

function DiscardStop() -> nat = { StopWith("stopped"); 0 }

/* The byte-count index is a dimension. At a concrete call, the flat
   word of width 16 and the payload of width 8 × 2 have the same digits. */
union FetchBytes ('n : Int), 'n > 0 = {
  FetchFault : unit,
  FetchData : bits(8 * 'n),
}

function BuildFetch forall 'n, 'n > 0.
  (count : int('n), bytes : bits(8 * 'n)) -> FetchBytes('n) = FetchData(bytes)

function ReadHalf(result : FetchBytes(2)) -> bits(16) =
  match result { FetchData(bytes) => bytes, FetchFault() => 0x0000 }

function ReadFixed(bytes : bits(16)) -> bits(16) = ReadHalf(FetchData(bytes))

function ReadBuilt(bytes : bits(16)) -> bits(16) = ReadHalf(BuildFetch(2, bytes))
