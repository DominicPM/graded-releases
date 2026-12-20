/* Equality of two arbitrary enum values, and a constructor-only comparison. */
enum Traffic = { Traffic_Red, Traffic_Amber, Traffic_Green }
enum Weather = { Weather_Rain, Weather_Sun }
val SameTraffic : (Traffic, Traffic) -> bool
function SameTraffic(left, right) = left == right
val DifferentTraffic : (Traffic, Traffic) -> bool
function DifferentTraffic(left, right) = left != right
val IsSunny : Weather -> bool
function IsSunny(value) = value == Weather_Sun

val IsNotSunny : Weather -> bool
function IsNotSunny(value) = value != Weather_Sun

val SunnyReversed : Weather -> bool
function SunnyReversed(value) = Weather_Sun == value

/* A singleton enumeration has no reachable wildcard alternative. */
enum Singleton = { Singleton_Only }
val SameSingleton : (Singleton, Singleton) -> bool
function SameSingleton(left, right) = left == right

/* The abstract dictionary belongs to the comparison and its generic
   caller. An enum caller provides the instance derived for its type. */
val Different : forall ('a : Type). ('a, 'a) -> bool
function Different(left, right) = left != right

val SwappedDifference : forall ('value : Type). ('value, 'value) -> bool
function SwappedDifference(left, right) = Different(right, left)

function DifferentWeather(left : Weather, right : Weather) -> bool =
    SwappedDifference(left, right)
