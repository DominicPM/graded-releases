[@@@warning "+4"]

(** Pragmas; see the interface. *)

type lint = Missing_documentation

type t = { allowed : lint list; range : Source.range }

let lints = [Missing_documentation, "missing_documentation"]

let spelling lint = List.assoc lint lints

let spelled (tokens : Lexer.token array) index text = index < Array.length tokens && Lexer.spelled tokens.(index) text

let starts tokens index =
  spelled tokens index "#" && spelled tokens (index + 1) "["
  && tokens.(index).range.stop = tokens.(index + 1).range.start

let extent tokens index =
  let count = Array.length tokens in
  let rec close depth cursor =
    if cursor >= count then count
    else if spelled tokens cursor "[" then close (depth + 1) (cursor + 1)
    else if spelled tokens cursor "]" then (if depth = 1 then cursor + 1 else close (depth - 1) (cursor + 1))
    else close depth (cursor + 1) in
  close 1 (index + 2)

let read (tokens : Lexer.token array) index =
  let count = Array.length tokens in
  let last = extent tokens index in
  let range first stop =
    Source.range tokens.(first).range.source tokens.(first).range.start tokens.(stop - 1).range.stop in
  let fail ?(code = Diagnostic.Pragma_syntax) at message =
    Error (Diagnostic.error ~code ~phase:Diagnostic.Parsing at message) in
  let wanted cursor expected =
    let found = if cursor < count then Some tokens.(cursor) else None in
    let at = if cursor < count then tokens.(cursor).range else range index last in
    fail at (Syntax_error.expected ~expected ~found) in
  let cursor = index + 2 in
  let word cursor = if cursor < last then Lexer.name_text tokens.(cursor).kind else None in
  match word cursor with
  | Some "allow" ->
      if not (spelled tokens (cursor + 1) "(") then wanted (cursor + 1) (Syntax_error.quoted "(")
      else
        let rec arguments cursor allowed =
          match word cursor with
          | Some name ->
              (match List.find_opt (fun (_, spelling) -> spelling = name) lints with
               | None ->
                   fail ~code:Diagnostic.Pragma_unknown tokens.(cursor).range
                     (Printf.sprintf "unknown lint %s; allow(…) names %s" (Syntax_error.quoted name)
                        (Syntax_error.listing (List.map (fun (_, spelling) -> Syntax_error.quoted spelling) lints)))
               | Some (lint, _) when List.mem lint allowed ->
                   fail tokens.(cursor).range (Printf.sprintf "%s is already allowed" (Syntax_error.quoted name))
               | Some (lint, _) ->
                   let allowed = lint :: allowed in
                   if spelled tokens (cursor + 1) "," then arguments (cursor + 2) allowed
                   else if not (spelled tokens (cursor + 1) ")") then wanted (cursor + 1) (Syntax_error.quoted ")")
                   else if cursor + 3 <> last then wanted (cursor + 2) (Syntax_error.quoted "]")
                   else Ok ({allowed = List.rev allowed; range = range index last}, last))
          | None -> wanted cursor "the name of a lint" in
        arguments (cursor + 2) []
  | Some name ->
      fail ~code:Diagnostic.Pragma_unknown tokens.(cursor).range
        (Printf.sprintf "unknown pragma %s; the pragma is allow(…)" (Syntax_error.quoted name))
  | None -> wanted cursor "a pragma, as allow(missing_documentation)"

let allows lint pragmas = List.find_opt (fun pragma -> List.mem lint pragma.allowed) pragmas

let to_string pragma =
  "#[allow(" ^ String.concat ", " (List.map spelling pragma.allowed) ^ ")]"
