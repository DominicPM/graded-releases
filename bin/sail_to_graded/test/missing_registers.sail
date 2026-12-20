/* A register whose zero-width type cannot be represented, and a caller. */
register Empty : bits(0)

val ReadEmpty : unit -> int
function ReadEmpty () = UInt(Empty)

val CallsReadEmpty : unit -> int
function CallsReadEmpty () = ReadEmpty()

register Supported : bits(8)
val ReadSupported : unit -> bits(8)
function ReadSupported () = Supported

val EmptyMatches : unit -> bool
function EmptyMatches () = Empty == Empty

struct UnsupportedRecord = {
  zero : bits(0)
}

struct DependentRecord = {
  original : UnsupportedRecord
}

register MissingRecord : UnsupportedRecord

val ReadMissingRecord : unit -> UnsupportedRecord
function ReadMissingRecord () = MissingRecord

val CallMissingRecord : unit -> UnsupportedRecord
function CallMissingRecord () = ReadMissingRecord()

val IgnoreRecord : UnsupportedRecord -> bool
function IgnoreRecord x = true

/* The constructor can be used internally even though the surrounding
   function's signature does not mention the refused union. */
union UnsupportedUnion = { Good : int, Zero : bits(0) }

val MatchUnsupportedUnion : int -> int
function MatchUnsupportedUnion x = match Good(x) { Good(y) => y, _ => 0 }

val CallMatchUnsupportedUnion : int -> int
function CallMatchUnsupportedUnion x = MatchUnsupportedUnion(x)
