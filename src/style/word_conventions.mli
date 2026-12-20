(** The library's spelling conventions for words: British spelling in prose
    and names, and full operation words in names. *)

val british : string -> string option
(** The British spelling of a word written the American way, keeping its
    capitalisation of the first letter, as [Some "normalised"] for
    ["normalized"], [Some "Colour"] for ["Color"] and [Some "centred"] for
    ["centered"]; [None] for any other word, among them words whose [-ize]
    is no suffix, such as [size] and [prize]. Only whole words are judged. *)

val abbreviation : string -> string option
(** The full word an opaque abbreviation of an arithmetic or membership
    operation stands for, as [Some "multiply"] for ["mul"]; [None] for any
    other word. *)
