(** The lexer never resolves a logical name or constructs a kernel object. *)
type kind =
  | Name of string
  | Type_variable of string
  | Numeral of string
  | Symbol of string
  | String of string
  | Character of Uchar.t
  | Heading_title of string
  | ML_block of Source.range
  | Documentation of Source.range

[@@@warning "+4"]

type token = { kind : kind; range : Source.range }

exception Error of Diagnostic.t

let spelling token = match token.kind with
  | Name text | Type_variable text | Numeral text | Symbol text -> text
  | String _ | Character _ | Heading_title _ | ML_block _ | Documentation _ -> Source.slice token.range

let spelled token literal =
  (* Whether [literal], from [offset] on, is the [length] bytes of [text] at [start]. *)
  let same offset text start length =
    String.length literal = offset + length &&
    let rec from index = index = length || (text.[start + index] = literal.[offset + index] && from (index + 1)) in
    from 0 in
  match token.kind with
  | Name text | Type_variable text | Numeral text | Symbol text -> String.equal text literal
  | String _ | Character _ | Heading_title _ | ML_block _ | Documentation _ ->
      same 0 (Source.text token.range.source) token.range.start (token.range.stop - token.range.start)

let name_start = function 'a'..'z' | 'A'..'Z' | '_' -> true | _ -> false

let name_continue = function '0'..'9' | '\'' -> true | c -> name_start c

let upper = function 'A'..'Z' -> true | _ -> false

let width c =
  let byte = Char.code c in
  if byte < 0x80 then 1 else if byte < 0xE0 then 2 else if byte < 0xF0 then 3 else 4

let digit = function '0'..'9' -> true | _ -> false

let hex = function '0'..'9' | 'a'..'f' | 'A'..'F' -> true | _ -> false

(** The value of a digit character in bases up to sixteen. *)
let digit_value = function
  | '0'..'9' as c -> Char.code c - Char.code '0'
  | 'a'..'f' as c -> Char.code c - Char.code 'a' + 10
  | c -> Char.code c - Char.code 'A' + 10

(** The radix a prefix letter after a leading [0] introduces: [x] or [X],
    [b] or [B], [o] or [O]. *)
let radix_of_prefix = function
  | 'x' | 'X' -> Some 16
  | 'b' | 'B' -> Some 2
  | 'o' | 'O' -> Some 8
  | _ -> None

(** The decimal numeral of the digits [text.[first .. last - 1]] in the
    radix, without leading zeros, by multiplying and adding through an array
    of decimal digits, so that no value is held in a machine integer. *)
let decimal_of_radix ~tick radix text first last =
  let significant = ref first in
  while !significant < last && text.[!significant] = '0' do tick (); incr significant done;
  let decimals = Array.make (2 * (last - !significant) + 1) 0 in
  let used = ref 0 in
  for index = !significant to last - 1 do
    tick ();
    let carry = ref (digit_value text.[index]) in
    for place = 0 to !used - 1 do
      tick ();
      let value = decimals.(place) * radix + !carry in
      decimals.(place) <- value mod 10;
      carry := value / 10
    done;
    while !carry > 0 do
      decimals.(!used) <- !carry mod 10;
      carry := !carry / 10;
      incr used
    done
  done;
  if !used = 0 then "0"
  else String.init !used (fun index -> tick (); Char.chr (Char.code '0' + decimals.(!used - 1 - index)))

(** Whether a lowercase Greek letter other than [λ], which is the binder,
    starts at [index]: a type variable. *)
let greek text index stop =
  if index + 1 >= stop then false
  else
    let first = Char.code text.[index] and second = Char.code text.[index + 1] in
    (first = 0xCE || first = 0xCF) &&
    let code = ((first land 0x1F) lsl 6) lor (second land 0x3F) in
    code >= 0x3B1 && code <= 0x3C9 && code <> 0x3BB

let type_variable name =
  let length = String.length name in
  greek name 0 length &&
  let rec subscripts index = index = length
    || (name.[index] = '\'' && subscripts (index + 1))
    || (index + 3 <= length && Ident.subscript name index && subscripts (index + 3))
    || (match Ident.mark name index with 0 -> false | mark -> subscripts (index + mark)) in
  subscripts 2

(* Whether a character would not show as itself in a literal: a control
   character, a space or mark that is invisible or reorders text, a
   noncharacter, or one for private use. *)
let unseen code =
  code < 0x20 || (code >= 0x7F && code <= 0x9F) || code = 0xAD || code = 0x061C || code = 0x180E
  || (code >= 0x2000 && code <= 0x200F) || (code >= 0x2028 && code <= 0x202F) || (code >= 0x205F && code <= 0x206F)
  || code = 0x3000 || code = 0xFEFF || code = 0x00A0 || (code >= 0xFDD0 && code <= 0xFDEF) || code land 0xFFFE = 0xFFFE
  || (code >= 0xE000 && code <= 0xF8FF) || code >= 0xF0000

(* A character that changes the direction in which the text around it is
   shown, so that what a reader sees is not the order in which it is read. *)
let bidirectional code =
  code = 0x061C || code = 0x200E || code = 0x200F || (code >= 0x202A && code <= 0x202E) || (code >= 0x2066 && code <= 0x2069)

(* What a message calls a character that does not show as itself. *)
let unseen_name code =
  let named = match code with
    | 0x00A0 -> "a no-break space"
    | 0x00AD -> "a soft hyphen"
    | 0x061C -> "an Arabic letter mark"
    | 0x200B -> "a zero-width space"
    | 0x200C -> "a zero-width non-joiner"
    | 0x200D -> "a zero-width joiner"
    | 0x200E -> "a left-to-right mark"
    | 0x200F -> "a right-to-left mark"
    | 0x2028 -> "a line separator"
    | 0x2029 -> "a paragraph separator"
    | 0x202A -> "a left-to-right embedding"
    | 0x202B -> "a right-to-left embedding"
    | 0x202C -> "a pop directional formatting"
    | 0x202D -> "a left-to-right override"
    | 0x202E -> "a right-to-left override"
    | 0x202F -> "a narrow no-break space"
    | 0x2060 -> "a word joiner"
    | 0x2066 -> "a left-to-right isolate"
    | 0x2067 -> "a right-to-left isolate"
    | 0x2068 -> "a first strong isolate"
    | 0x2069 -> "a pop directional isolate"
    | 0x3000 -> "an ideographic space"
    | 0xFEFF -> "a byte order mark"
    | code when code >= 0x2000 && code <= 0x200A || code = 0x205F -> "a typographic space"
    | code when code <= 0x9F -> "a control character"
    | code when code >= 0xE000 && code <= 0xF8FF || code >= 0xF0000 && code land 0xFFFE <> 0xFFFE -> "a private-use character"
    | code when code >= 0xFDD0 && code <= 0xFDEF || code land 0xFFFE = 0xFFFE -> "a noncharacter"
    | _ -> "an invisible character" in
  Printf.sprintf "%s (U+%04X)" named code

(* Whether what replaces a character that does not show as itself is a
   space, for one that looks like a space, or nothing. *)
let spacing code =
  code = 0x0B || code = 0x0C || code = 0x00A0 || (code >= 0x2000 && code <= 0x200A) || code = 0x202F || code = 0x205F || code = 0x3000

(** A character that cannot be seen, or looks like a space, starting at
    [index]: its length, how a message describes it, and what to write
    instead. Text that only looks right would otherwise lex as an unknown
    symbol and fail far from its cause. Every such character is one of
    ASCII's controls or outside ASCII; tab, line feed and carriage return,
    the controls that are layout, never reach here. *)
let invisible text index =
  let byte = Char.code text.[index] in
  if byte < 0x80 then if unseen byte then Some (1, unseen_name byte, if spacing byte then " " else "") else None
  else
    let decoded = String.get_utf_8_uchar text index in
    let code = Uchar.to_int (Uchar.utf_decode_uchar decoded) in
    if unseen code then Some (Uchar.utf_decode_length decoded, unseen_name code, if spacing code then " " else "")
    else None

(** The first character from [index] to [stop] that changes the direction
    in which text is shown, and its length. Each is encoded in UTF-8
    beginning with byte 0xD8 or 0xE2, so only those are decoded. *)
let first_bidirectional text index stop =
  let rec from index =
    if index >= stop then None
    else match text.[index] with
      | '\xD8' | '\xE2' ->
          let decoded = String.get_utf_8_uchar text index in
          let code = Uchar.to_int (Uchar.utf_decode_uchar decoded) in
          if bidirectional code then Some (index, Uchar.utf_decode_length decoded, code)
          else from (index + Uchar.utf_decode_length decoded)
      | _ -> from (index + 1) in
  from index

let name_text = function
  | Name text -> Some text
  | Type_variable _ | Numeral _ | Symbol _ | String _ | Character _ | Heading_title _ | ML_block _ | Documentation _ -> None

let type_variable_text = function
  | Type_variable text -> Some text
  | Name _ | Numeral _ | Symbol _ | String _ | Character _ | Heading_title _ | ML_block _ | Documentation _ -> None

let string_text = function
  | String text -> Some text
  | Name _ | Type_variable _ | Numeral _ | Symbol _ | Character _ | Heading_title _ | ML_block _ | Documentation _ -> None

let character_value = function
  | Character value -> Some value
  | Name _ | Type_variable _ | Numeral _ | Symbol _ | String _ | Heading_title _ | ML_block _ | Documentation _ -> None

let numeral_text = function
  | Numeral text -> Some text
  | Name _ | Type_variable _ | Symbol _ | String _ | Character _ | Heading_title _ | ML_block _ | Documentation _ -> None

let symbol_text = function
  | Symbol text -> Some text
  | Name _ | Type_variable _ | Numeral _ | String _ | Character _ | Heading_title _ | ML_block _ | Documentation _ -> None

let heading_title_text = function
  | Heading_title text -> Some text
  | Name _ | Type_variable _ | Numeral _ | Symbol _ | String _ | Character _ | ML_block _ | Documentation _ -> None

let ml_block_range = function
  | ML_block range -> Some range
  | Name _ | Type_variable _ | Numeral _ | Symbol _ | String _ | Character _ | Heading_title _ | Documentation _ -> None

let documentation_range = function
  | Documentation range -> Some range
  | Name _ | Type_variable _ | Numeral _ | Symbol _ | String _ | Character _ | Heading_title _ | ML_block _ -> None

let is_literal_text = function
  | String _ | Character _ | ML_block _ -> true
  | Name _ | Type_variable _ | Numeral _ | Symbol _ | Heading_title _ | Documentation _ -> false

let is_documentation = function
  | Documentation _ -> true
  | Name _ | Type_variable _ | Numeral _ | Symbol _ | String _ | Character _ | Heading_title _ | ML_block _ -> false

(** An embedded OCaml block is the brace after [ML Name :] or after the first
    block's [=]. Reading the shape from the preceding tokens, rather than from
    a count set by [ML], means a command that uses the word [ML] otherwise, as
    [method ML = Mod.value] does, cannot turn a later brace into OCaml. *)
let ml_block_follows tokens =
  let is_documentation token = match token.kind with
    | Documentation _ -> true
    | Name _ | Type_variable _ | Numeral _ | Symbol _ | String _ | Character _ | Heading_title _ | ML_block _ -> false
  and is_symbol text token = match token.kind with
    | Symbol spelled -> String.equal spelled text
    | Name _ | Type_variable _ | Numeral _ | String _ | Character _ | Heading_title _ | ML_block _ | Documentation _ -> false
  and is_ml_block token = match token.kind with
    | ML_block _ -> true
    | Name _ | Type_variable _ | Numeral _ | Symbol _ | String _ | Character _ | Heading_title _ | Documentation _ -> false
  and name_is accept token = match token.kind with
    | Name text -> accept text
    | Type_variable _ | Numeral _ | Symbol _ | String _ | Character _ | Heading_title _ | ML_block _ | Documentation _ -> false in
  let rec significant count = function
    | [] -> []
    | _ when count = 0 -> []
    | token :: rest when is_documentation token -> significant count rest
    | token :: rest -> token :: significant (count - 1) rest in
  match significant 3 tokens with
  | first :: second :: third :: _
    when is_symbol ":" first && name_is (fun _ -> true) second && name_is (String.equal "ML") third -> true
  | first :: second :: _ -> is_symbol "=" first && is_ml_block second
  | [] | [_] -> false

(** Symbol spellings indexed by their first byte, longest first, so a
    position is matched against the few spellings that can start there. *)
type symbols = string list array

let symbols spellings =
  if List.exists (( = ) "") spellings then invalid_arg "lexer: empty symbol spelling";
  let table = Array.make 256 [] in
  List.sort_uniq (fun a b ->
      let by_length = Int.compare (String.length b) (String.length a) in
      if by_length = 0 then String.compare a b else by_length) spellings
  |> List.rev |> List.iter (fun symbol ->
      let first = Char.code symbol.[0] in
      table.(first) <- symbol :: table.(first));
  table

let no_symbols = symbols []

let command_tokens = 100_000

let radix_numeral_digits = 4096

(* The deepest nesting of comments read. *)
let comment_nesting = 256

(* [limit] bounds the tokens read, where one is given. *)
(* The tokens of a list given newest first, in source order. [Array.of_list]
   fills an array too large for the minor heap with its young first token
   only after a minor collection, which stops every domain, and discovery
   lexes thousands of theories on many domains at once. Joining arrays the
   minor heap holds, of at most its 256 words an object, writes the whole
   into the major heap without one. *)
let array_of_reversed reversed =
  let rec gather chunks chunk size = function
    | [] -> Array.concat (Array.of_list chunk :: chunks)
    | token :: earlier ->
        if size = 256 then gather (Array.of_list chunk :: chunks) [token] 1 earlier
        else gather chunks (token :: chunk) (size + 1) earlier in
  gather [] [] 0 reversed

let stray_documentation = "This documentation comment documents nothing; write // for commentary."

let read ~headings ~embedded_ml ~documentation ~symbols ~limit ~max_nesting ~cancelled ~on_comment ?on_failure input =
  if Option.fold ~none:false ~some:(fun limit -> limit < 0) limit || max_nesting < 1 then
    invalid_arg "lexer: invalid resource limit";
  let steps = ref 0 in
  let poll () =
    if cancelled () then raise Control_exception.Cancelled;
    Work_budget.step () in
  let tick () =
    incr steps;
    if !steps >= 1024 then (steps := 0; poll ()) in
  if cancelled () then raise Control_exception.Cancelled;
  let source = input.Source.source in
  let text = Source.text source in
  let stop = input.stop in
  let range first last = Source.range source first last in
  (* Nowhere, not even in a comment or a literal, where it would reorder
     how the code around it is shown: a literal writes it as an escape. *)
  (match first_bidirectional text input.start stop with
   | Some (first, length, code) ->
       raise (Error {(Diagnostic.error ~code:Diagnostic.Lex_invisible ~phase:Diagnostic.Lexing (range first (first + length))
                        (Printf.sprintf "%s is not allowed anywhere in source text, since it changes the order in which the text around it is shown; a literal writes it \\u{%X}"
                           (unseen_name code) code))
                     with suggestions = [{title = "Delete it"; edits = [{range = range first (first + length); replacement = ""}]}]})
   | None -> ());
  let fail code first last message =
    raise (Error (Diagnostic.error ~code ~phase:Diagnostic.Lexing (range first last) message)) in
  (* A literal the input ends inside is reported at its opening quote, with
     where the input ends, rather than across the whole rest of the input. *)
  let unterminated first literal =
    raise (Error {(Diagnostic.error ~code:Diagnostic.Lex_unterminated ~phase:Diagnostic.Lexing (range first (first + 1))
                     ("unterminated " ^ literal ^ " literal"))
                  with related = [{range = range stop stop; message = "the input ends here"}]}) in
  let starts index literal =
    tick ();
    let length = String.length literal in
    index + length <= stop &&
    let rec same offset = offset = length || (tick (); text.[index + offset] = literal.[offset] && same (offset + 1)) in
    same 0 in
  let balanced first opening closing =
    let depth = ref 1 in
    let cursor = ref (first + String.length opening) in
    let openings = ref [first] in
    while !depth > 0 do
      tick ();
      if !cursor >= stop then
        (* Reported at the opening that is never closed, which a nested
           comment makes the innermost one still open, rather than across
           the whole rest of the input. *)
        raise (Error {(Diagnostic.error ~code:Diagnostic.Lex_unterminated ~phase:Diagnostic.Lexing
                         (range (List.hd !openings) (List.hd !openings + String.length opening))
                         (Printf.sprintf "\u{201C}%s\u{201D} is never closed by \u{201C}%s\u{201D}" opening closing))
                      with related = [{range = range stop stop; message = "the input ends here"}]});
      if starts !cursor opening then (
        incr depth;
        openings := !cursor :: !openings;
        if !depth > max_nesting then
          fail Diagnostic.Lex_nesting !cursor (!cursor + String.length opening)
            (Printf.sprintf "comments nest more than %d deep, the most the lexer reads" max_nesting);
        cursor := !cursor + String.length opening)
      else if starts !cursor closing then (
        decr depth;
        openings := (match !openings with _ :: rest -> rest | [] -> []);
        cursor := !cursor + String.length closing)
      else cursor := !cursor + width text.[!cursor]
    done;
    !cursor in
  (* A combining mark belongs to the letter before it: [R̂] and [x̄] are
     names, [θ̂] a type variable. A symbol in scope that begins with the mark
     claims it instead, as a notation written with a postfix bar over its
     operand, [n̄], does. A mark after a digit or a symbol is not attached:
     brackets pair alike however they are marked, and a symbol carrying a
     mark is one a notation declares. *)
  let attached index =
    match Ident.mark text index with
    | 0 -> 0
    | length when index + length > stop -> 0
    | length -> if List.exists (starts index) symbols.(Char.code text.[index]) then 0 else length in
  let rec marked index = match attached index with 0 -> index | length -> tick (); marked (index + length) in
  (* A subscript digit continues a name, as in [N₁], but never begins one. *)
  let continuation index =
    if name_continue text.[index] then 1
    else if index + 3 <= stop && Ident.subscript text index then 3
    else attached index in
  let scan_name first =
    let cursor = ref (first + 1) in
    let continue_name () =
      let rec go () = if !cursor < stop then match continuation !cursor with 0 -> () | n -> tick (); cursor := !cursor + n; go () in
      go () in
    continue_name ();
    let component = ref first in
    while upper text.[!component] && !cursor + 1 < stop && text.[!cursor] = '.'
          && name_start text.[!cursor + 1] do
      tick ();
      incr cursor;
      component := !cursor;
      continue_name ()
    done;
    !cursor in
  (* The character at [index] of a string or character literal opened at
     [first], and the index after it: a character as written, or an escape. *)
  let scalar ~literal first index =
    if text.[index] = '\\' then (
      let invalid last = fail Diagnostic.Lex_escape index last
          (Printf.sprintf "invalid %s escape; the escapes are \\\\, \\\", \\', \\n, \\t and \\u{…}" literal) in
      if index + 1 >= stop then unterminated first literal;
      match text.[index + 1] with
      | '\\' | '"' | '\'' as c -> Uchar.of_char c, index + 2
      | 'n' -> Uchar.of_char '\n', index + 2
      | 't' -> Uchar.of_char '\t', index + 2
      | 'u' when index + 2 < stop && text.[index + 2] = '{' ->
          let digits = index + 3 in
          let close = ref digits in
          while !close < stop && hex text.[!close] do tick (); incr close done;
          let count = !close - digits in
          if !close >= stop || text.[!close] <> '}' || count < 1 || count > 6 then invalid !close;
          let code = int_of_string ("0x" ^ String.sub text digits count) in
          if not (Uchar.is_valid code) then invalid (!close + 1);
          Uchar.of_int code, !close + 1
      | c -> invalid (index + 1 + width c))
    else
      let decoded = String.get_utf_8_uchar text index in
      Uchar.utf_decode_uchar decoded, index + Uchar.utf_decode_length decoded in
  let brackets = ref 0 in
  (* Whether only spaces and tabs come before [index] on its line. *)
  let begins_line index =
    let rec back index =
      index <= input.start || match text.[index - 1] with
        | ' ' | '\t' -> back (index - 1)
        | '\n' | '\r' -> true
        | _ -> false in
    back index in
  (* Whether the last token read makes a command word after it continue the
     command, as [.], [+] and [=] do ({!Keywords.continuing}). *)
  let continued = function
    | {kind = Symbol ("." | "+" | "="); _} :: _ -> true
    | {kind = Symbol _ | Name _ | Type_variable _ | Numeral _ | String _ | Character _ | Heading_title _
               | ML_block _ | Documentation _; _} :: _ | [] -> false in
  let count = ref 0 in
  let tokens = ref [] in
  let emit first last kind =
    incr count;
    (match limit with
     | Some limit when !count > limit ->
         fail Diagnostic.Lex_tokens first last
           (Printf.sprintf "the text read has more than %d tokens, the most one command or term may have" limit)
     | _ -> ());
    tokens := {kind; range = range first last} :: !tokens in
  (* A name between backticks, as [`coprime`] or [`Divisibility.coprime`], is
     an infix operator. Each backtick is a symbol of its own and the name
     between them is read as it is anywhere, components and dots alike, so
     that the grammar resolves it as any other name. Nothing else may stand
     between the backticks, so a backtick that does not close such a name is
     an error at once, rather than an unknown symbol failing far from its
     cause. Returns the index after the closing backtick. *)
  let backticked first =
    let rec components index parts =
      if index < stop && name_start text.[index] then
        let last = scan_name index in
        let parts = (index, last, Name (String.sub text index (last - index))) :: parts in
        if last + 1 < stop && text.[last] = '.' && name_start text.[last + 1] then
          components (last + 1) ((last, last + 1, Symbol ".") :: parts)
        else Some (last, parts)
      else None in
    match components (first + 1) [] with
    | Some (last, parts) when last < stop && text.[last] = '`' ->
        emit first (first + 1) (Symbol "`");
        List.iter (fun (from, until, kind) -> emit from until kind) (List.rev parts);
        emit last (last + 1) (Symbol "`");
        last + 1
    | Some _ | None ->
        (* The next backtick on the line, or where the line ends. *)
        let rec closing index =
          if index >= stop || text.[index] = '\n' || text.[index] = '\r' then index
          else if text.[index] = '`' then index
          else (tick (); closing (index + width text.[index])) in
        let close = closing (first + 1) in
        if close < stop && text.[close] = '`' then
          fail Diagnostic.Lex_backtick first (close + 1)
            "between backticks goes one name, possibly qualified, as in a `coprime` b, which applies coprime to a and b"
        else
          raise (Error {(Diagnostic.error ~code:Diagnostic.Lex_unterminated ~phase:Diagnostic.Lexing (range first (first + 1))
                           "this backtick is never closed: an operator in backticks is one name between two backticks on one line, as in a `coprime` b")
                        with related = [{range = range close close;
                                         message = if close >= stop then "the input ends here" else "the line ends here"}]}) in
  let cursor = ref input.start in
  try
  while !cursor < stop do
    tick ();
    let first = !cursor in
    match text.[first] with
    | ' ' | '\t' | '\n' | '\r' -> incr cursor
    | '/' when starts first "///" && not (starts first "////") ->
        let body = first + 3 in
        let last = ref body in
        while !last < stop && text.[!last] <> '\n' && text.[!last] <> '\r' do
          tick ();
          last := !last + width text.[!last]
        done;
        if not documentation then
          fail Diagnostic.Lex_documentation first !last stray_documentation;
        emit first !last (Documentation (range body !last));
        cursor := !last
    | '/' when starts first "//" ->
        let last = ref (first + 2) in
        while !last < stop && text.[!last] <> '\n' && text.[!last] <> '\r' do
          tick ();
          last := !last + width text.[!last]
        done;
        on_comment (range first !last);
        cursor := !last
    | '/' when starts first "/*" ->
        let last = balanced first "/*" "*/" in
        on_comment (range first last);
        cursor := last
    | '"' ->
        (* The source is valid UTF-8 and every escape denotes a Unicode
           scalar value, so the decoded text is valid UTF-8. *)
        let decoded = Buffer.create 16 in
        let last = ref (first + 1) in
        while !last >= stop || text.[!last] <> '"' do
          tick ();
          if !last >= stop then unterminated first "string";
          let character, next = scalar ~literal:"string" first !last in
          Buffer.add_utf_8_uchar decoded character;
          last := next
        done;
        emit first (!last + 1) (String (Buffer.contents decoded));
        cursor := !last + 1
    | '\'' ->
        if first + 1 >= stop then unterminated first "character";
        if text.[first + 1] = '\'' then
          fail Diagnostic.Lex_character first (first + 2) "a character literal holds one character; write '\\'' for an apostrophe";
        let character, next = scalar ~literal:"character" first (first + 1) in
        if next >= stop || text.[next] <> '\'' then
          fail Diagnostic.Lex_character first (min stop (next + 1)) "a character literal holds exactly one character, closed by '";
        emit first (next + 1) (Character character);
        cursor := next + 1
    | c when digit c ->
        (* A numeral is a run of digits, or [0x], [0b] or [0o] and a run of
           digits of that base, whose text is its value in decimal; unless a
           longer symbol begins here. *)
        let in_run radix character = if radix = 16 then hex character else digit character in
        let radix = if c = '0' && first + 2 < stop then
            match radix_of_prefix text.[first + 1] with
            | Some radix when in_run radix text.[first + 2] -> Some radix
            | _ -> None
          else None in
        let last = ref (first + 1) in
        (match radix with
         | None -> while !last < stop && digit text.[!last] do tick (); incr last done
         | Some radix ->
             last := first + 2;
             while !last < stop && in_run radix text.[!last] do tick (); incr last done);
        (match List.find_opt (starts first) symbols.(Char.code c) with
         | Some symbol when first + String.length symbol > !last ->
             emit first (first + String.length symbol) (Symbol symbol);
             cursor := first + String.length symbol
         | _ ->
             let value = match radix with
               | None -> String.sub text first (!last - first)
               | Some radix ->
                   let rec invalid index = index < !last && (tick (); digit_value text.[index] >= radix || invalid (index + 1)) in
                   if invalid (first + 2) then
                     fail Diagnostic.Lex_numeral first !last
                       (if radix = 2 then "a binary literal has only the digits 0 and 1"
                        else "an octal literal has only the digits 0 to 7");
                   let significant = ref (first + 2) in
                   while !significant < !last && text.[!significant] = '0' do tick (); incr significant done;
                   if !last - !significant > radix_numeral_digits then
                     fail Diagnostic.Lex_numeral first !last
                       (Printf.sprintf "a %s literal has more than %d significant digits"
                          (match radix with 2 -> "binary" | 8 -> "octal" | _ -> "hexadecimal") radix_numeral_digits);
                   decimal_of_radix ~tick radix text (first + 2) !last in
             emit first !last (Numeral value);
             cursor := !last)
    | c when name_start c ->
        let last = scan_name first in
        let name = String.sub text first (last - first) in
        let command = begins_line first && not (continued !tokens) in
        if (headings || embedded_ml) && List.mem name ["section"; "subsection"; "subsubsection"; "ML"] && command then
          (* A command at the start of a line begins afresh, as the parser
             divides commands: a bracket an earlier command left open does
             not stop it being a heading or its braces being OCaml. *)
          brackets := 0;
        emit first last (Name name);
        cursor := last;
        (* Only a command is a heading: the word elsewhere, as in
           [def section …] or [using foo.section], is a name. *)
        if headings && command && List.mem name ["section"; "subsection"; "subsubsection"] then (
          while !cursor < stop && text.[!cursor] <> '\n' && text.[!cursor] <> '\r' do
            tick ();
            cursor := !cursor + width text.[!cursor]
          done;
          let title = String.sub text last (!cursor - last) |> String.trim in
          emit last !cursor (Heading_title title))
    | '`' when not (List.exists (starts first) symbols.(Char.code '`')) -> cursor := backticked first
    | '{' when embedded_ml && !brackets = 0 && ml_block_follows !tokens ->
        (match Ocaml_fragment.block ~max_nesting ~poll input ~start:first with
         | Error diagnostic -> raise (Error diagnostic)
         | Ok (body, last) ->
             emit first last (ML_block body);
             cursor := last)
    | _ ->
        (match text.[first] with
         | '(' | '{' -> incr brackets
         | ')' | '}' -> brackets := max 0 (!brackets - 1)
         | _ -> ());
        (match invisible text first with
         | Some (length, description, replacement) ->
             raise (Error {(Diagnostic.error ~code:Diagnostic.Lex_invisible ~phase:Diagnostic.Lexing (range first (first + length))
                              (description ^ " is not allowed in source text"))
                           with suggestions = [{title = (if replacement = "" then "Delete it" else "Replace it with a space");
                                                edits = [{range = range first (first + length); replacement}]}]})
         | None -> ());
        (* A symbol that ends as a name does, as [@c] does, is not read
           where a name would continue it: [@card] is [@] and [card]. *)
        let whole symbol =
          starts first symbol &&
          let last = first + String.length symbol in
          not (name_continue symbol.[String.length symbol - 1] && last < stop && continuation last > 0) in
        match List.find_opt whole symbols.(Char.code text.[first]) with
        | Some symbol ->
            let last = first + String.length symbol in
            emit first last (Symbol symbol);
            cursor := last
        | None when greek text first stop ->
            (* Subscript digits and marks continue a type variable, as in
               [α₁] and [θ̂]. *)
            let last = ref (marked (first + 2)) in
            while !last < stop && (text.[!last] = '\'' || (!last + 3 <= stop && Ident.subscript text !last)) do
              tick ();
              last := marked (!last + (if text.[!last] = '\'' then 1 else 3))
            done;
            emit first !last (Type_variable (String.sub text first (!last - first)));
            cursor := !last
        | None ->
            (match Precomposed.decomposed text first with
             | Some (length, decomposition) ->
                 let marks = ref [] in
                 let index = ref (width decomposition.[0]) in
                 while !index < String.length decomposition do
                   let decoded = String.get_utf_8_uchar decomposition !index in
                   marks := Printf.sprintf "U+%04X" (Uchar.to_int (Uchar.utf_decode_uchar decoded)) :: !marks;
                   index := !index + Uchar.utf_decode_length decoded
                 done;
                 let letter = String.sub decomposition 0 (width decomposition.[0]) in
                 raise (Error {(Diagnostic.error ~code:Diagnostic.Lex_precomposed ~phase:Diagnostic.Lexing (range first (first + length))
                                  (Printf.sprintf "%s is a precomposed letter; a name writes it as the letter %s followed by the combining %s %s"
                                     (String.sub text first length) letter
                                     (if List.length !marks = 1 then "mark" else "marks")
                                     (String.concat " and " (List.rev !marks))))
                               with suggestions = [{title = "Decompose it"; edits = [{range = range first (first + length); replacement = decomposition}]}]})
             | None -> ());
            let last = first + width text.[first] in
            emit first last (Symbol (String.sub text first (last - first)));
            cursor := last
  done;
  array_of_reversed !tokens
  with Error _ as error ->
    Option.iter (fun report -> report (array_of_reversed !tokens)) on_failure;
    raise error

let scan ?(headings = false) ?(embedded_ml = false) ?(documentation = false) ?(symbols = no_symbols)
    ?(max_tokens = command_tokens) ?(max_nesting = comment_nesting) ?(cancelled = fun () -> false) ?on_failure input =
  Callback_guard.protect cancelled @@ fun cancelled ->
  read ~headings ~embedded_ml ~documentation ~symbols ~limit:(Some max_tokens) ~max_nesting ~cancelled ~on_comment:ignore ?on_failure input

(* A theory is not bounded as a whole: every token takes at least one byte
   of it, and the parser bounds each command it reads. *)
let scan_theory ?(cancelled = fun () -> false) ?(on_comment = ignore) ?on_failure input =
  Callback_guard.protect cancelled @@ fun cancelled ->
  read ~headings:true ~embedded_ml:true ~documentation:true ~symbols:no_symbols ~limit:None ~max_nesting:comment_nesting ~cancelled ~on_comment ?on_failure input

let name text =
  let source = Source.make ~uri:"<name>" ~version:0 text in
  match scan (Source.whole source) with
  | exception Error _ -> false
  | [| token |] ->
      (match token.kind with
       | Name named -> String.equal named text
       | Type_variable _ | Numeral _ | Symbol _ | String _ | Character _ | Heading_title _ | ML_block _ | Documentation _ -> false)
  | _ -> false

let backticked text =
  let length = String.length text in
  (* Only text that opens and closes with a backtick, and is valid UTF-8, is
     worth reading: anything else is refused before a source is built. *)
  if length < 3 || text.[0] <> '`' || text.[length - 1] <> '`' || Option.is_some (Text.invalid_offset text) then None
  else
  let source = Source.make ~uri:"<backticked operator>" ~version:0 text in
  let named (token : token) = match token.kind with
    | Name _ -> true
    | Symbol "." -> true
    | Symbol _ | Type_variable _ | Numeral _ | String _ | Character _ | Heading_title _ | ML_block _ | Documentation _ -> false in
  match scan (Source.whole source) with
  | exception Error _ -> None
  | tokens ->
      let count = Array.length tokens in
      if count >= 3 && String.length text >= 2 && text.[0] = '`'
         && spelled tokens.(0) "`" && spelled tokens.(count - 1) "`" && tokens.(count - 1).range.stop = String.length text
         && Array.for_all named (Array.sub tokens 1 (count - 2))
      then Some (String.sub text 1 (String.length text - 2))
      else None

(** Write a character of a literal closed by [delimiter], escaping the
    delimiter, a backslash and the characters that would not show as
    themselves. *)
let add_literal_character buffer delimiter character =
  match Uchar.to_int character with
  | 0x5C -> Buffer.add_string buffer "\\\\"
  | code when code = Char.code delimiter -> Buffer.add_char buffer '\\'; Buffer.add_char buffer delimiter
  | 0x0A -> Buffer.add_string buffer "\\n"
  | 0x09 -> Buffer.add_string buffer "\\t"
  | code when unseen code -> Buffer.add_string buffer (Printf.sprintf "\\u{%X}" code)
  | _ -> Buffer.add_utf_8_uchar buffer character

let quote text =
  let buffer = Buffer.create (String.length text + 2) in
  Buffer.add_char buffer '"';
  let rec from index =
    if index < String.length text then (
      let decoded = String.get_utf_8_uchar text index in
      add_literal_character buffer '"' (Uchar.utf_decode_uchar decoded);
      from (index + Uchar.utf_decode_length decoded)) in
  from 0;
  Buffer.add_char buffer '"';
  Buffer.contents buffer

let quote_character character =
  let buffer = Buffer.create 8 in
  Buffer.add_char buffer '\'';
  add_literal_character buffer '\'' character;
  Buffer.add_char buffer '\'';
  Buffer.contents buffer
