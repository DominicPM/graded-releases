/* Literal lists preserve their element types, record values and order. */
struct EventSelector = { event : int, selector : bits(8) }
let selectors : list(EventSelector) = [|
    struct EventSelector { event = 2, selector = 0x01 },
    struct EventSelector { event = 3, selector = 0x02 }
|]
function EmptySelectors() -> list(EventSelector) = [||]
function IntegerList(n : nat, i : int) -> list(int) = [|n, i|]
function Singleton forall ('a : Type). (value : 'a) -> list('a) = [|value|]

function First forall ('a : Type). (entries : list('a)) -> option('a) =
    match entries {
        [||] => None(),
        head :: _ => Some(head)
    }

function FirstOfPair(entries : list(int)) -> option(int) =
    match entries {
        [|first, _|] => Some(first),
        _ => None()
    }

/* The range constrains the natural argument without changing the integer
   representation of the option's payload. */
function BoundedOption(n : range(0, 12)) -> option(range(1, 12)) =
    if n == 0 then None() else Some(n)

function ReadBounded(value : option(range(1, 12))) -> nat =
    match value {
        None() => 0,
        Some(n) => n
    }

$include <result.sail>

function BoundedResult(n : range(0, 12)) -> result((bool, range(0, 12)), unit) =
    Ok((true, n))

function ReadResult(value : result((bool, range(0, 12)), unit)) -> nat =
    match value {
        Ok((_, n)) => n,
        Err(_) => 0
    }

/* The list argument decreases even when the other argument changes. */
function ListTotal(total : int, entries : list(int)) -> int =
    match entries {
        [||] => total,
        head :: rest => if head < 0 then return total else ListTotal(total + head, rest)
    }

/* Matching a list does not make a call on the original argument decrease. */
function RepeatFirst(entries : list(int)) -> int =
    match entries {
        [||] => 0,
        _ :: _ => RepeatFirst(entries)
    }
