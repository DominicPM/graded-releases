/* Enumerations: an enumeration whose constructors share a prefix, a
   function matching on it, and a function returning it, as the model's
   MemType and BranchType are used. */

enum BranchType = {
    BranchType_DIRCALL,
    BranchType_INDCALL,
    BranchType_ERET,
    BranchType_DBGEXIT,
    BranchType_RET,
    BranchType_DIR,
    BranchType_INDIR,
    BranchType_EXCEPTION,
    BranchType_RESET,
    BranchType_UNKNOWN
}

val IsCall : BranchType -> bool

function IsCall branch_type = match branch_type {
    BranchType_DIRCALL => true,
    BranchType_INDCALL => true,
    _ => false
}

val BranchKind : (bits(1), bool) -> BranchType

function BranchKind (link, indirect) =
    if link == 0b1 then {
        if indirect then BranchType_INDCALL else BranchType_DIRCALL
    } else {
        if indirect then BranchType_INDIR else BranchType_DIR
    }
/* A union constructor's tuple is one payload, both when it is constructed
   and when it is matched. A unit component must not remove that payload. */
union TupleValue = { TupleCase : (unit, int), TupleEmpty : unit }

val MakeTupleValue : int -> TupleValue
function MakeTupleValue x = TupleCase((), x)

val ReadTupleValue : TupleValue -> int
function ReadTupleValue v = match v { TupleCase((), x) => x, TupleEmpty() => 0 }

val UnitFromEmpty : TupleValue -> option(unit)
function UnitFromEmpty v = match v { TupleCase(_, _) => None(), TupleEmpty(x) => Some(x) }

val MakeSomeUnit : unit -> option(unit)
function MakeSomeUnit () = Some(())

val HasSomeUnit : option(unit) -> bool
function HasSomeUnit v = match v { Some(()) => true, None() => false }
