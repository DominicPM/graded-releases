[@@@warning "+4"]

(** Readers word their syntax errors through these, so the messages agree. *)

let quoted spelling = "\u{201C}" ^ spelling ^ "\u{201D}"

let found (token : Lexer.token option) = match token with
  | None -> "the end of the input"
  | Some {kind = String _; _} -> "a string literal"
  | Some {kind = Heading_title _; _} -> "a heading title"
  | Some {kind = ML_block _; _} -> "an OCaml block"
  | Some {kind = Documentation _; _} -> "a documentation comment"
  | Some ({kind = Name _ | Type_variable _ | Numeral _ | Symbol _ | Character _; _} as token) ->
      quoted (Lexer.spelling token)

let rec listing = function
  | [] -> ""
  | [only] -> only
  | [first; second] -> first ^ " or " ^ second
  | first :: rest -> first ^ ", " ^ listing rest

let expected ~expected ~found:token = Printf.sprintf "expected %s, found %s" expected (found token)

let unexpected spelling = "unexpected " ^ quoted spelling

let greek_term_variable = "Greek letters are type variables; a term variable needs a Latin name"

let unclosed ~opening ~expected:wanted ~found = Printf.sprintf "unclosed %s: %s" (quoted opening) (expected ~expected:wanted ~found)
