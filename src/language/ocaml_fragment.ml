[@@@warning "+4"]

(** One lexical scanner serves theory framing and antiquotation extraction.
    OCaml strings and comments retain their own rules; quotation bodies use
    the surrounding mathematical language's Rust/C comments. *)
type quotation_kind = Term | Type | Theorem | Theorems

type quotation = { kind : quotation_kind; body : Source.range; range : Source.range }

type fragment = Text of Source.range | Quotation of quotation

type scanner = { input : Source.range; text : string; max_nesting : int; poll : unit -> unit; mutable work : int }

exception Rejected of Diagnostic.t

let scanner ?(max_nesting = 256) ?(poll = fun () -> ()) input =
  if max_nesting < 1 then invalid_arg "OCaml fragment nesting limit must be positive";
  {input; text = Source.text input.Source.source; max_nesting; poll; work = 0}

let tick scan =
  scan.work <- scan.work + 1;
  if scan.work land 1023 = 0 then scan.poll ()

let advance scan cursor = tick scan; incr cursor

let starts scan index literal =
  let length = String.length literal in
  let rec matches offset =
    offset = length || (tick scan; scan.text.[index + offset] = literal.[offset] && matches (offset + 1)) in
  tick scan;
  index + length <= scan.input.stop && matches 0

let width scan index = tick scan; Uchar.utf_decode_length (String.get_utf_8_uchar scan.text index)

let range scan first last = Source.range scan.input.source first last

let reject ?(code = Diagnostic.Lex_ocaml) scan first last message =
  raise (Rejected (Diagnostic.error ~code ~phase:Diagnostic.Lexing (range scan first last) message))

let string scan first =
  let cursor = ref (first + 1) in
  while !cursor < scan.input.stop && scan.text.[!cursor] <> '"' do
    if scan.text.[!cursor] = '\\' then advance scan cursor;
    if !cursor < scan.input.stop then cursor := !cursor + width scan !cursor
  done;
  if !cursor = scan.input.stop then reject scan first !cursor "unterminated OCaml string";
  !cursor + 1

let quoted scan first =
  if not (starts scan first "{") then None
  else
    let cursor = ref (first + 1) in
    if !cursor < scan.input.stop && scan.text.[!cursor] = '%' then (
      advance scan cursor;
      if !cursor < scan.input.stop && scan.text.[!cursor] = '%' then advance scan cursor;
      while !cursor < scan.input.stop && (match scan.text.[!cursor] with
          | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' | '\'' | '.' -> true
          | _ -> false) do advance scan cursor done;
      while !cursor < scan.input.stop && (match scan.text.[!cursor] with
          | ' ' | '\t' | '\r' | '\n' -> true | _ -> false) do advance scan cursor done);
    let delimiter_start = !cursor in
    while !cursor < scan.input.stop && (match scan.text.[!cursor] with 'a'..'z' | '_' -> true | _ -> false) do advance scan cursor done;
    if !cursor = scan.input.stop || scan.text.[!cursor] <> '|' then None
    else (
      let delimiter = String.sub scan.text delimiter_start (!cursor - delimiter_start) in
      let closing = "|" ^ delimiter ^ "}" in
      advance scan cursor;
      while !cursor < scan.input.stop && not (starts scan !cursor closing) do cursor := !cursor + width scan !cursor done;
      if !cursor = scan.input.stop then reject scan first !cursor "unterminated OCaml quoted string";
      Some (!cursor + String.length closing))

let character scan first =
  if first + 2 >= scan.input.stop || scan.text.[first] <> '\'' then None
  else if scan.text.[first + 1] <> '\\' then (
    let closing = first + 1 + width scan (first + 1) in
    if closing < scan.input.stop && scan.text.[closing] = '\'' then Some (closing + 1) else None)
  else
    let cursor = ref (first + 2) in
    if !cursor < scan.input.stop && (scan.text.[!cursor] = '\'' || scan.text.[!cursor] = '\\') then advance scan cursor;
    while !cursor < min scan.input.stop (first + 8) && scan.text.[!cursor] <> '\'' do advance scan cursor done;
    if !cursor < scan.input.stop && scan.text.[!cursor] = '\'' then Some (!cursor + 1) else None

let literal scan index =
  if scan.text.[index] = '"' then Some (string scan index)
  else match quoted scan index with Some _ as last -> last | None -> character scan index

let comment scan first =
  let cursor = ref (first + 2) in
  let depth = ref 1 in
  while !depth > 0 do
    if !cursor >= scan.input.stop then reject scan first !cursor "unterminated OCaml comment";
    if starts scan !cursor "(*" then (
      incr depth;
      if !depth > scan.max_nesting then reject scan first !cursor "OCaml comment nesting limit exceeded";
      cursor := !cursor + 2)
    else if starts scan !cursor "*)" then (decr depth; cursor := !cursor + 2)
    else match literal scan !cursor with
      | Some last -> cursor := last
      | None -> cursor := !cursor + width scan !cursor
  done;
  !cursor

let skip scan index =
  if starts scan index "(*" then Some (comment scan index) else literal scan index

let math_comment scan first =
  let cursor = ref (first + 2) in
  if starts scan first "//" then (
    while !cursor < scan.input.stop && scan.text.[!cursor] <> '\n' && scan.text.[!cursor] <> '\r' do
      cursor := !cursor + width scan !cursor done)
  else (
    let depth = ref 1 in
    while !depth > 0 do
      if !cursor >= scan.input.stop then reject scan first !cursor "unterminated mathematical comment";
      if starts scan !cursor "/*" then (
        incr depth;
        if !depth > scan.max_nesting then reject scan first !cursor "mathematical comment nesting limit exceeded";
        cursor := !cursor + 2)
      else if starts scan !cursor "*/" then (decr depth; cursor := !cursor + 2)
      else cursor := !cursor + width scan !cursor
    done);
  !cursor

(* The end of a mathematical character literal opening at [first], as
   ['}'] or ['\u{7D}'] is, so that the brace it holds closes nothing; none
   where the apostrophe ends a name, as in [x'], or opens no literal. *)
let character scan body_start first =
  let text = scan.text and stop = scan.input.stop in
  let name_character c = c = '_' || c = '\'' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')
                         || Char.code c >= 0x80 in
  if (first > body_start && name_character text.[first - 1]) || first + 2 >= stop then None
  else if text.[first + 1] = '\\' then
    (* An escape runs to the next apostrophe on its line. *)
    let rec close index =
      if index >= stop || text.[index] = '\n' then None
      else if text.[index] = '\'' then Some (index + 1)
      else (tick scan; close (index + 1)) in
    close (first + 3)
  else
    let after = first + 1 + width scan (first + 1) in
    if after < stop && text.[after] = '\'' then Some (after + 1) else None

let quotation scan first =
  let cursor = ref (first + 2) in
  let whitespace = function ' ' | '\t' | '\r' | '\n' -> true | _ -> false in
  while !cursor < scan.input.stop && whitespace scan.text.[!cursor] do advance scan cursor done;
  let kind_start = !cursor in
  while !cursor < scan.input.stop && (match scan.text.[!cursor] with 'a'..'z' -> true | _ -> false) do advance scan cursor done;
  let kind = match String.sub scan.text kind_start (!cursor - kind_start) with
    | "term" -> Term | "type" -> Type | "thm" -> Theorem | "thms" -> Theorems
    | _ -> reject ~code:Diagnostic.Lex_antiquotation scan kind_start !cursor "expected term, type, thm or thms" in
  if !cursor = scan.input.stop || not (whitespace scan.text.[!cursor]) then
    reject ~code:Diagnostic.Lex_antiquotation scan first !cursor "expected whitespace after the antiquotation kind";
  while !cursor < scan.input.stop && whitespace scan.text.[!cursor] do advance scan cursor done;
  let body_start = !cursor in
  let depth = ref 1 in
  while !depth > 0 do
    if !cursor >= scan.input.stop then reject ~code:Diagnostic.Lex_antiquotation scan first !cursor "unterminated antiquotation";
    if starts scan !cursor "/*" || starts scan !cursor "//" then cursor := math_comment scan !cursor
    else if scan.text.[!cursor] = '"' then cursor := string scan !cursor
    else match if scan.text.[!cursor] = '\'' then character scan body_start !cursor else None with
    | Some last -> cursor := last
    | None ->
      (match scan.text.[!cursor] with
       | '{' ->
           incr depth;
           if !depth > scan.max_nesting then reject scan first !cursor "antiquotation nesting limit exceeded"
       | '}' -> decr depth
       | _ -> ());
      cursor := !cursor + width scan !cursor
  done;
  let body_stop = ref (!cursor - 1) in
  while !body_stop > body_start && whitespace scan.text.[!body_stop - 1] do tick scan; decr body_stop done;
  if body_start = !body_stop then reject ~code:Diagnostic.Lex_antiquotation scan first !cursor "empty antiquotation";
  {kind; body = range scan body_start !body_stop; range = range scan first !cursor}, !cursor

let block ?max_nesting ?poll input ~start =
  let scan = scanner ?max_nesting ?poll input in
  if start < input.start || start >= input.stop || scan.text.[start] <> '{' then
    invalid_arg "OCaml fragment must start at an opening brace";
  try
    let cursor = ref (start + 1) in
    let depth = ref 1 in
    while !depth > 0 do
      if !cursor >= input.stop then reject scan start !cursor "unterminated embedded OCaml block";
      if starts scan !cursor "@{" then cursor := snd (quotation scan !cursor)
      else match skip scan !cursor with
        | Some last -> cursor := last
        | None ->
            (match scan.text.[!cursor] with
             | '{' ->
                 incr depth;
                 if !depth > scan.max_nesting then reject scan start !cursor "OCaml block nesting limit exceeded"
             | '}' -> decr depth
             | _ -> ());
            cursor := !cursor + width scan !cursor
    done;
    Ok (range scan (start + 1) (!cursor - 1), !cursor)
  with Rejected diagnostic -> Error diagnostic

let fragments ?max_nesting ?poll input =
  let scan = scanner ?max_nesting ?poll input in
  try
    let cursor = ref input.Source.start and first = ref input.start in
    let result = ref [] in
    let text last = if !first < last then result := Text (range scan !first last) :: !result in
    while !cursor < input.stop do
      if starts scan !cursor "@{" then (
        text !cursor;
        let quotation, last = quotation scan !cursor in
        result := Quotation quotation :: !result;
        cursor := last;
        first := last)
      else match skip scan !cursor with
        | Some last -> cursor := last
        | None -> cursor := !cursor + width scan !cursor
    done;
    text input.stop;
    Ok (List.rev !result)
  with Rejected diagnostic -> Error diagnostic
