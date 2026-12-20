/* A refused constant must not be referenced by emitted declarations. */
val sqrt = pure "sqrt_real" : real -> real

let RootTwo : real = sqrt(2.0)
let TwiceRoot : real = RootTwo

val ReadRoot : unit -> real
function ReadRoot () = RootTwo

val ReadTwice : unit -> real
function ReadTwice () = TwiceRoot

val CallsReadRoot : unit -> real
function CallsReadRoot () = ReadRoot()

let Good : int = 3
val ReadGood : unit -> int
function ReadGood () = Good

let (RootPart, OnePart) = (sqrt(2.0), 1)
val ReadTuplePart : unit -> int
function ReadTuplePart () = OnePart
val ReadRootPart : unit -> real
function ReadRootPart () = RootPart

val BrokenFunction : real -> real
function BrokenFunction x = sqrt(x)
let FromBrokenFunction : real = BrokenFunction(2.0)
val ReadFromBrokenFunction : unit -> real
function ReadFromBrokenFunction () = FromBrokenFunction

val ComputeFromBroken : unit -> real
function ComputeFromBroken () = FromBrokenFunction
let ThroughTwoFunctions : real = ComputeFromBroken()
val ReadThroughTwoFunctions : unit -> real
function ReadThroughTwoFunctions () = ThroughTwoFunctions

val GoodFunction : int -> int
function GoodFunction x = x + 1
let FromGoodFunction : int = GoodFunction(2)
val ReadFromGoodFunction : unit -> int
function ReadFromGoodFunction () = FromGoodFunction

val ForwardFirst : int -> int
val ForwardLater : int -> int
function ForwardFirst x = ForwardLater(x)
function ForwardLater x = x + 1
