(** The positive binary numbers of the generated theories, written as numerals.

    A key or code is a positive number of the library's type [num], whose
    constructors spell it in binary. The generated text writes 1 as the
    constructor of the role [one] and every larger number as a decimal
    numeral, which the notation bundle of the role [numerals] reads as that
    [num], except where {!settled} explains; a theory that writes such a numeral states its declarations
    inside [context includes … where … end] for the bundle. *)

(** [literal library k] is the text of the positive number [k], recording the
    roles it uses. It fails with [Invalid_argument] when [k] is not positive. *)
val literal : Library.t -> int -> string

(** [settled library k] is the positive number [k] as its last binary digit
    applied to the numeral of the rest, as [Bit1 2056] for 4113, which the
    elaborator reads as the same [num] as the numeral [4113]. A numeral is
    read either as a [num] or as a natural number, and the elaborator
    settles which only where the numeral's position fixes its type, as the
    argument of a constructor such as [Shift] or [Bit1] does; where it does
    not, as for an entry of a list or of a trie of numbers, the readings of
    a few numerals together already exceed its limit, and a type annotation
    does not settle them. Such entries are therefore written this way. *)
val settled : Library.t -> int -> string

(** [bundles library] is the notation bundles that the numerals written since
    the table's last {!Library.reset} need: the bundle of the role [numerals],
    if any numeral above 1 was written, and nothing otherwise. *)
val bundles : Library.t -> string list
