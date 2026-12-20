/* Documentation: a declaration with an entry in the docstring table
   carries it, and one without an entry, or a record with a field that
   has none, is translated all the same, with no sentence in its place. */

enum Colour = {Colour_Red, Colour_Green}

struct Paint = {
    colour : Colour,
    coats : bits(2)
}

register PAINT : Paint

val Recoat : Paint -> Paint

function Recoat p = {p with coats = p.coats + 0b01}
