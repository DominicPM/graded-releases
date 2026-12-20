(** Precomposed letters, which the lexer refuses with their decomposed
    spelling. A name or type variable carries its marks as combining
    characters after the letter, as [ā] written [a] and U+0304 is: one
    spelling for each name, so that two names that look alike are alike. *)

val decomposed : string -> int -> (int * string) option
(** [decomposed text index]: where the character at byte [index] of [text]
    is a precomposed letter whose canonical decomposition is a letter that
    begins a name or a type variable followed by combining marks, its length
    in bytes and that decomposition, which reads as a name or a type
    variable. [None] for any other character, an ASCII one or invalid
    UTF-8. *)
