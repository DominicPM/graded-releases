/* Strings: Sail's string is the library's string type, and a literal is
   written in double quotes with its quotation marks, backslashes, line
   breaks and tabs escaped. Two strings are compared by the library's
   decidable equality of strings. */

union exception = {
    Error_See : string,
    Error_Undefined : unit
}

val See : unit -> unit

function See () = throw(Error_See("the \"ADD\" alias\\"))

val Separator : unit -> string

function Separator () = "\t\n"

val SameName : (string, string) -> bool

function SameName (name, other) = name == other

function IntegerText(number : int) -> string = dec_str(number)

val DecStr = pure "dec_str" : int -> string
function ArmIntegerText(number : int) -> string = DecStr(number)

$include <mapping.sail>
$include <hex_bits_signed.sail>
$include <dec_bits.sail>

function JoinNames(left : string, right : string) -> string = string_append(left, right)

function AssemblySpacing(left : string, right : string) -> string =
    string_append(left, string_append(sep(()), right))

function AssemblyImmediates(offset : bits(20), index : bits(3)) -> string =
    AssemblySpacing(hex_bits_signed_20(offset), dec_bits_3(index))

function TextSize(text : string) -> nat = string_length(text)

function TextPrefix(text : string, count : nat) -> string = string_take(text, count)

function TextSuffix(text : string, count : nat) -> string = string_drop(text, count)

function LowerHex(number : int) -> string = hex_str(number)

function UpperHex(number : int) -> string = hex_str_upper(number)

function WordText forall 'n, 'n > 0. (value : bits('n)) -> string = bits_str(value)

val extend_for_text : forall 'n 'm, 'm >= 'n. (int('m), bits('n)) -> bits('m)
function extend_for_text (width, value) = sail_zero_extend(value, width)

/* Formatting uses the runtime width to pad the digits. The extended word
   itself has no fixed type at this call. */
function PaddedWordText forall 'n, 'n >= 0. (value : bits('n)) -> string =
    bits_str(extend_for_text((3 - emod_nat(sizeof('n) + 3, 4)) + sizeof('n), value))
