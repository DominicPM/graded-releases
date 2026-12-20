/* One-constructor patterns destructure arguments without inventing a default. */
union RegisterIndex = { RegisterIndex : bits(5) }
union AddressValue = { AddressValue : bits(64) }
union PayloadBox ('a : Type) = { PayloadBox : 'a }
union WrappedIndex = { WrappedIndex : RegisterIndex }

val IndexOffset : (RegisterIndex, int) -> int
function IndexOffset(RegisterIndex(r), argument) = unsigned(r) + argument
val AddressDigits : AddressValue -> bits(64)
function AddressDigits(AddressValue(a)) = a
val UnboxPayload : forall ('a : Type). PayloadBox('a) -> 'a
function UnboxPayload(PayloadBox(value)) = value
val NestedIndex : WrappedIndex -> bits(5)
function NestedIndex(WrappedIndex(RegisterIndex(r))) = r

register SavedAddress : bits(64)
val SaveAddress : AddressValue -> unit
function SaveAddress(AddressValue(value)) = SavedAddress = value

/* An ignored argument tuple still receives each argument. */
val IgnoreBoth : (int, bool) -> unit
function IgnoreBoth(_) = ()
function CallIgnoreBoth(n : int, b : bool) -> unit = IgnoreBoth(n, b)

val MergedArguments : (bool, int) -> int
scattered function MergedArguments
function clause MergedArguments(true, n) = n
function clause MergedArguments(false, n) = 1 - n
end MergedArguments
function CallMergedArguments(test : bool, n : int) -> int = MergedArguments(test, n)

function NegateFlag(flag : bool) -> bool = not_bool(flag)

/* The union stores a range as an integer even though its values are
   nonnegative. Construction and matching must agree on that carrier. */
union Slot = { Slot : range(0, 3) }
function ToSlot(bits_index : bits(2)) -> Slot = Slot(unsigned(bits_index))
val SlotTag : Slot -> bits(8)
function SlotTag(Slot(index)) =
    if index == 0 then 0x10
    else if index == 1 then 0x20
    else if index == 2 then 0x30
    else 0x40

/* Destructuring the named product keeps the stored integer representation
   of its index, even though Sail proves the index nonnegative. */
type SlotNumber = range(0, 3)
type SlotEntry = (SlotNumber, bool)
union WrappedEntry = { Entry : SlotEntry }

function EntryNumber(entry : WrappedEntry) -> int = match entry {
    Entry(payload) => {
        let (index, _) = payload;
        index
    }
}
