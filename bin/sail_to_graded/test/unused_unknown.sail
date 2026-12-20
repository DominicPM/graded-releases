/* Unused UNKNOWNs and user-defined names may still request or mutate state. */
register Counter : int

val undefined_side_effect : unit -> int
function undefined_side_effect () = {
  Counter = 1;
  return(7)
}

val CallsUndefinedSideEffect : unit -> int
function CallsUndefinedSideEffect () = {
  let unused = undefined_side_effect();
  return(0)
}

val UnusedUnknown : unit -> int
function UnusedUnknown () = {
  let unused : bits(8) = undefined;
  return(3)
}

val UnusedBoolean : unit -> int
function UnusedBoolean () = {
  let unused : bool = undefined;
  return(4)
}

val UnknownText : unit -> string
function UnknownText () = undefined

val UnusedText : unit -> int
function UnusedText () = {
  let unused : string = undefined;
  return(5)
}

val Advance : unit -> unit
function Advance () = { Counter = 2; () }

val KeepUnit : (unit, int) -> int
function KeepUnit (_, y) = y

val CallWithUnit : unit -> int
function CallWithUnit () = KeepUnit(Advance(), 7)

val IdentityUnit : unit -> unit
function IdentityUnit x = x

val CallIdentityUnit : unit -> unit
function CallIdentityUnit () = IdentityUnit(())

val ExitAfterAdvance : unit -> int
function ExitAfterAdvance () = exit(Advance())

val ExitAfterUnknown : unit -> int
function ExitAfterUnknown () = exit(undefined)

/* An overwritten enum choice is still a typed observable prompt. */
enum Colour = {Red, Blue}
val OverwrittenEnum : unit -> Colour
function OverwrittenEnum () = {
  selected : Colour = undefined;
  selected = Red;
  return(selected)
}

/* The first integer choice is observable even though the value is replaced. */
val OverwrittenInteger : unit -> int
function OverwrittenInteger () = {
  selected : int = undefined;
  selected = 7;
  return(selected)
}

/* A used integer choice keeps the ordinary inferred result type. */
val UsedInteger : unit -> int
function UsedInteger () = {
  let selected : int = undefined;
  return(selected)
}

val OverwrittenNatural : unit -> nat
function OverwrittenNatural () = {
  selected : nat = undefined;
  selected = 7;
  return(selected)
}
