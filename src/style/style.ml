[@@@warning "+4"]

(** Mechanical source-style checks for Graded theories. *)

(* A style rule concerns a few of the many forms of command, step and token
   and passes over the rest, so a catch-all in a rule is the rule's meaning.
   Rules opt out of the fragile-match warning individually for that reason;
   where several rules ask one question it is asked once, here. *)

let[@warning "-4"] is_import (command : Theory_syntax.command) =
  match command.node with Import _ -> true | _ -> false

let[@warning "-4"] opens_scope (command : Theory_syntax.command) =
  match command.node with
  | Scope (Command.Namespace _ | Include_scope _) | Context _ | Locale {opening = true; _} -> true
  | _ -> false

let[@warning "-4"] closes_scope (command : Theory_syntax.command) =
  match command.node with Scope Command.End -> true | _ -> false

(* The statement whose clauses a lemma or locale writes. *)
let[@warning "-4"] stated_clauses (node : Theory_syntax.node) =
  match node with
  | Lemma lemma -> Some lemma.statement
  | Locale {context; _} -> Some context
  | _ -> None

let[@warning "-4"] applied_tactic (item : Proof_text.step) =
  match item.node with Apply tactic -> Some tactic | _ -> None

let contains = Text.contains

let blank line = String.trim line = ""

let indent_of line =
  let rec count i = if i < String.length line && line.[i] = ' ' then count (i + 1) else i in
  count 0

let trimmed = String.trim
let starts prefix text = String.starts_with ~prefix text
let first_word line = match String.split_on_char ' ' (trimmed line) with word :: _ -> word | [] -> ""
let comment line = starts "//" (trimmed line)
let documentation line = starts "///" (trimmed line) && not (starts "////" (trimmed line))

(* One reading of a theory's text, which every rule shares: its lines as
   written, its tokens and comments from one lexical scan, and its one parse.
   [code] is the lines with comments blanked and each literal's text reduced
   to a single [x], keeping byte offsets and line breaks, so that strings,
   comments and embedded OCaml cannot contribute keywords. Documentation is a
   token and remains for its own rules. A text that does not lex has no
   tokens, and its code is its raw lines. *)
(* A repair replaces the bytes from [start] to [stop] of the text read with
   [replacement]. A rule that knows how its finding is corrected proposes
   the edits that correct it, as one group applied whole or not at all. *)
type edit = { start : int; stop : int; replacement : string }

type reading = {
  source : Source.t;
  raw : string list;
  lexed : (Lexer.token array * Source.range list) option;
  code : string list;
  parsed : (Theory_syntax.t, Diagnostic.t * Diagnostic.t list) result;
  propose : edit list -> unit;
}

let read ?(propose = ignore) text =
  let source = Source.make ~uri:"style" ~version:0 text in
  let comments = ref [] in
  let lexed =
    try
      let tokens = Lexer.scan_theory ~on_comment:(fun range -> comments := range :: !comments) (Source.whole source) in
      Some (tokens, List.rev !comments)
    with Lexer.Error _ -> None in
  let raw = String.split_on_char '\n' text in
  let code = match lexed with
    | None -> raw
    | Some (tokens, _) ->
        let masked = Bytes.init (String.length text) (fun i -> if text.[i] = '\n' || text.[i] = '\r' then text.[i] else ' ') in
        Array.iter (fun (token : Lexer.token) ->
            let start = token.range.start and length = token.range.stop - token.range.start in
            if not (Lexer.is_literal_text token.kind) then Bytes.blit_string text start masked start length
            else if length > 0 then Bytes.set masked start 'x') tokens;
        String.split_on_char '\n' (Bytes.to_string masked) in
  {source; raw; lexed; code; parsed = Theory_syntax.parse source; propose}

(* Edits that correct layout. Each is [None] where the correction cannot be
   made by changing whitespace alone, as for a line indented with a tab. *)
let line_start source line = Source.offset source {line; character = 0}

let line_of source offset = (Source.position source offset).line

(* Whether only spaces come before the offset on its line. *)
let first_on_line source offset =
  let start = line_start source (line_of source offset) in
  let text = Source.text source in
  let rec spaces i = i >= offset || (text.[i] = ' ' && spaces (i + 1)) in
  spaces start

(* The edit that indents a nonblank line to a column, if spaces indent it. *)
let reindent source line column =
  let text = Source.line source line in
  let indent = indent_of text in
  if column < 0 || (indent < String.length text && text.[indent] = '\t') then None
  else if blank text || indent = column then Some []
  else
    let start = line_start source line in
    Some [{start; stop = start + indent; replacement = String.make column ' '}]

(* Move the nonblank lines from [first] to [last] by [delta] columns. *)
let shift source first last delta =
  let rec go line edits =
    if line > last then Some edits
    else
      let text = Source.line source line in
      match reindent source line (indent_of text + delta) with
      | Some more -> go (line + 1) (more @ edits)
      | None -> None in
  if delta = 0 then Some [] else go first []

(* Move the lines of a range by [delta] columns, when the range begins its line. *)
let shift_range (range : Source.range) delta =
  let source = range.source in
  if not (first_on_line source range.start) then None
  else shift source (line_of source range.start) (line_of source range.stop) delta

(* An empty line before a line. *)
let blank_before source line =
  let start = line_start source line in
  {start; stop = start; replacement = "\n"}

(* Delete a blank line. *)
let delete_line source line =
  let start = line_start source line in
  let stop = min (String.length (Source.text source)) (start + String.length (Source.line source line) + 1) in
  {start; stop; replacement = ""}

(* Begin a new line at the offset, indented to [column], replacing the
   spaces before it; [blank] leaves an empty line between. *)
let break_before ?(blank = false) source offset column =
  let text = Source.text source in
  let rec back i = if i > 0 && (text.[i - 1] = ' ' || text.[i - 1] = '\t') then back (i - 1) else i in
  let start = back offset in
  if start = 0 || text.[start - 1] = '\n' then None
  else Some [{start; stop = offset; replacement = (if blank then "\n\n" else "\n") ^ String.make column ' '}]

(* The display column of an offset: the characters before it on its line. *)
let column source offset =
  let text = Source.text source in
  let start = line_start source (line_of source offset) in
  let count = ref 0 in
  for i = start to offset - 1 do
    if Char.code text.[i] land 0xC0 <> 0x80 then incr count
  done;
  !count

(* Put a range at a column: move its lines, or begin a line with it. *)
let place (range : Source.range) column =
  let source = range.source in
  if first_on_line source range.start then
    shift_range range (column - indent_of (Source.line source (line_of source range.start)))
  else break_before source range.start column

let tokens_of (reading : reading) = match reading.lexed with Some (tokens, _) -> tokens | None -> [||]

(* The tokens that begin within a range, found by binary search. *)
let tokens_in (reading : reading) (range : Source.range) =
  let tokens = tokens_of reading in
  let rec first low high =
    if low >= high then low
    else let middle = (low + high) / 2 in
      if tokens.(middle).range.start < range.start then first (middle + 1) high else first low middle in
  let rec collect index acc =
    if index >= Array.length tokens || tokens.(index).range.start >= range.stop then List.rev acc
    else collect (index + 1) (tokens.(index) :: acc) in
  collect (first 0 (Array.length tokens)) []

let spellings reading range = List.map Lexer.spelling (tokens_in reading range)

(* A new line beginning at [offset], where an [and] is, right-aligned with
   its group's head, the last of [keywords] before it. Never with an
   earlier [and], which may share a line with another clause, or begin one
   not yet aligned. *)
let break_clause (reading : reading) offset keywords =
  let source = reading.source in
  let keyword = Array.fold_left (fun found (token : Lexer.token) ->
      if token.range.stop <= offset && List.mem (Lexer.spelling token) keywords
      then Some token else found) None (tokens_of reading) in
  Option.bind keyword (fun (token : Lexer.token) ->
      break_before source offset (column source token.range.start + String.length (Lexer.spelling token) - 3))

(* The last token ending by an offset, and the first starting from one. *)
let token_before (reading : reading) offset =
  Array.fold_left (fun found (token : Lexer.token) -> if token.range.stop <= offset then Some token else found)
    None (tokens_of reading)

let token_from (reading : reading) offset =
  Array.find_opt (fun (token : Lexer.token) -> token.range.start >= offset) (tokens_of reading)

(* The [and] token between two ranges, if any. *)
let separator (reading : reading) (first : Source.range) (second : Source.range) =
  Array.find_opt (fun (token : Lexer.token) ->
      token.range.start >= first.stop && token.range.stop <= second.start && Lexer.spelling token = "and")
    (tokens_of reading)

let propose (reading : reading) = function
  | Some (_ :: _ as edits) -> reading.propose edits
  | Some [] | None -> ()

(* Whether each line holds nothing but the interior of a block comment or a
   literal, which the spacing checks do not inspect. A line comment is
   commentary on its line and is checked like code. *)
let opaque_lines reading =
  let text = Source.text reading.source in
  let marks = Array.make (String.length text) false in
  let mark (range : Source.range) = for i = range.start to range.stop - 1 do marks.(i) <- true done in
  Option.iter (fun (tokens, comments) ->
      Array.iter (fun (token : Lexer.token) -> if Lexer.is_literal_text token.kind then mark token.range) tokens;
      List.iter (fun (range : Source.range) -> if text.[range.start + 1] = '*' then mark range) comments)
    reading.lexed;
  let offset = ref 0 in
  List.map (fun line ->
      let first = !offset and last = !offset + String.length line in
      let has_opaque = ref false and has_code = ref false in
      for i = first to last - 1 do
        if marks.(i) then has_opaque := true
        else if text.[i] <> ' ' && text.[i] <> '\t' && text.[i] <> '\r' then has_code := true
      done;
      if first = last && first < Array.length marks && marks.(first) then has_opaque := true;
      offset := min (String.length text) (last + 1);
      !has_opaque && not !has_code) reading.raw

(* Separate declarations by exactly one blank line; no stray spaces. *)
let spacing reading =
  let ignored = opaque_lines reading in
  let rec go number previous lines ignored = match lines, ignored with
    | [], _ -> []
    | _ :: rest, skip :: skips when skip -> go (number + 1) false rest skips
    | line :: rest, _ :: skips ->
        let rec tab_in_indent i =
          i < String.length line && (line.[i] = '\t' || (line.[i] = ' ' && tab_in_indent (i + 1))) in
        let here =
          (if not (blank line) && tab_in_indent 0 then [number, "a tab is used in indentation"] else [])
          @ (if blank line && previous then [number, "more than one blank line in a row"] else [])
          @ (if not (blank line) && String.length line > 0 &&
                List.mem line.[String.length line - 1] [' '; '\t'] &&
                not (documentation line && String.ends_with ~suffix:"  " line)
             then [number, "trailing whitespace"] else [])
          @ (if blank line && line <> "" then [number, "a blank line holds spaces"] else []) in
        let start = line_start reading.source (number - 1) in
        let rec content i = if i > 0 && (line.[i - 1] = ' ' || line.[i - 1] = '\t') then content (i - 1) else i in
        List.iter (fun (_, message) ->
            propose reading (match message with
              | "more than one blank line in a row" -> Some [delete_line reading.source (number - 1)]
              | "trailing whitespace" | "a blank line holds spaces" ->
                  Some [{start = start + content (String.length line); stop = start + String.length line; replacement = ""}]
              | _ -> None)) here;
        here @ go (number + 1) (blank line) rest skips
    | _ -> [] in
  go 1 false reading.raw ignored

(* Documentation is set off from what precedes it by a blank line, unless it
   opens a scope or documents one member among several. *)
let declaration_keywords = List.filter (( <> ) "end") Keywords.commands

(* A field or constructor signature such as [quotient : ℕ] may be named by a
   declaration keyword; no declaration puts a colon directly after its keyword. *)
let member_signature line =
  match List.filter (( <> ) "") (String.split_on_char ' ' (trimmed line)) with
  | _ :: ":" :: _ -> true
  | _ -> false

let documentation_spacing reading lines code =
  let array = Array.of_list lines in
  let visible = Array.of_list code in
  let count = Array.length array in
  let found = ref [] in
  Array.iteri (fun i _ ->
      if documentation visible.(i) && i > 0 && not (documentation visible.(i - 1)) then begin
        let after = ref i in
        while !after < count && documentation visible.(!after) do incr after done;
        while !after < count && starts "#[" (trimmed visible.(!after)) do incr after done;
        let previous = array.(i - 1) in
        if (not (blank previous)) && not (String.ends_with ~suffix:"where" (trimmed previous))
           && !after < count && List.mem (first_word visible.(!after)) declaration_keywords
           && not (member_signature visible.(!after))
        then begin
          propose reading (Some [blank_before reading.source i]);
          found := (i + 1, "documentation is not preceded by a blank line") :: !found
        end
      end) array;
  List.rev !found

(* Documentation attaches to what follows it however many blank lines come
   between, so a blank line within a block or after it only detaches the
   text from its subject for a reader. Each such line is removed. *)
let detached_documentation reading =
  let tokens = tokens_of reading and source = reading.source in
  List.concat (List.init (max 0 (Array.length tokens - 1)) (fun index ->
      let token = tokens.(index) and next = tokens.(index + 1) in
      if not (Lexer.is_documentation token.kind) then []
      else
        let first = line_of source token.range.stop + 1 and last = line_of source next.range.start - 1 in
        List.filter_map (fun line ->
            if blank (Source.line source line) then begin
              propose reading (Some [delete_line source line]);
              Some (line + 1, "a blank line separates documentation from what it documents")
            end
            else None) (List.init (max 0 (last - first + 1)) (fun offset -> first + offset))))

(* The imports form one block after the header, in alphabetical order. *)
let parsed_imports reading =
  let source = reading.source in
  match reading.parsed with
  | Error _ -> None  (* The structural checks report the parse failure. *)
  | Ok document ->
      let imported = List.map (fun (import : Theory_syntax.import) -> Theory_name.to_string import.path, import.site) document.imports in
      let additional = List.filter_map (fun[@warning "-4"] (command : Theory_syntax.command) -> match command.node with
          | Import {path; _} ->
              let name = Ident.to_string path in
              let line = (Source.position source command.range.start).line in
              if List.exists (fun (other, range) -> other = name && (Source.position source range.Source.start).line = line) imported
              then None else Some (name, command.range)
          | _ -> None) document.commands in
      let paths = List.sort (fun (_, a) (_, b) -> Int.compare a.Source.start b.Source.start) (imported @ additional) in
      Some (source, imported, paths, document.commands)

let imports reading =
  match parsed_imports reading with
  | None -> []
  | Some (source, imported, _, _) ->
      let names = List.map fst imported in
      if names = List.sort String.compare names then []
      else match imported with
        | [] -> []
        | (_, range) :: _ ->
            (* Imports one to a line, on consecutive lines, are sorted by
               moving their lines. *)
            let lines = List.map (fun (name, (site : Source.range)) -> name, line_of source site.start) imported in
            let first = snd (List.hd lines) in
            let own (name, line) =
              let text = trimmed (Source.line source line) in
              List.exists (fun prefix ->
                  let head = prefix ^ name in
                  starts head text &&
                  (let rest = String.sub text (String.length head) (String.length text - String.length head) in
                   rest = "" || starts " as " rest || starts " public" rest)) ["import "; "open import "] in
            if List.mapi (fun index (_, line) -> line - first = index) lines |> List.for_all Fun.id
               && List.for_all own lines then begin
              let last = first + List.length lines - 1 in
              let sorted = List.sort (fun (a, _) (b, _) -> String.compare a b) lines in
              let start = line_start source first in
              let stop = line_start source last + String.length (Source.line source last) in
              propose reading (Some [{start; stop; replacement =
                String.concat "\n" (List.map (fun (_, line) -> Source.line source line) sorted)}])
            end;
            [(Source.position source range.start).line + 1, "imports are not alphabetized by theory name"]

let import_layout reading =
  match parsed_imports reading, reading.lexed with
  | None, _ | _, None -> []
  | Some (source, _, paths, commands), Some (tokens, _) ->
      let tokens = Array.to_list tokens in
      let import_extent range =
        let text = trimmed (Source.slice range) in
        if starts "open" text || starts "import" text then range.Source.start, range.stop
        else
        let rec preceding prior last = function
          | (token : Lexer.token) :: rest when token.range.stop <= range.Source.start ->
              preceding last (Some token) rest
          | rest -> prior, last, rest in
        let prior, previous, rest = preceding None None tokens in
        let rest = List.drop_while (fun (token : Lexer.token) -> token.range.start < range.stop) rest in
        let rec suffix finish = function
          | (token : Lexer.token) :: alias :: rest when Lexer.spelling token = "as" ->
              suffix alias.range.stop rest
          | (token : Lexer.token) :: rest when Lexer.spelling token = "public" ->
              suffix token.range.stop rest
          | _ -> finish in
        let start = match prior, previous with
          | Some open_token, Some import_token
              when Lexer.spelling open_token = "open" && Lexer.spelling import_token = "import" ->
              open_token.range.start
          | _, Some token -> token.range.start
          | _, None -> range.start in
        start, suffix range.stop rest in
      let split = List.filter_map (fun (_, range) ->
          let start, stop = import_extent range in
          let first = (Source.position source start).line and last = (Source.position source stop).line in
          if first <> last then Some (first + 1, "an import spans multiple lines") else None) paths in
      let rec check = function
        | (_, first) :: ((_, second) :: _ as rest) ->
            let before = (Source.position source first.Source.stop).line in
            let after = (Source.position source second.Source.start).line in
            let interrupted = List.exists (fun (command : Theory_syntax.command) ->
                not (is_import command) && command.range.start > first.stop && command.range.start < second.start) commands in
            let rec blank_between line =
              line < after && (blank (Source.line source line) || blank_between (line + 1)) in
            let issue =
              if interrupted then []
              else if before = after then begin
                propose reading (break_before source (fst (import_extent second)) (indent_of (Source.line source before)));
                [(after + 1, "imports share a line")]
              end
              else if blank_between (before + 1) then begin
                propose reading (Some (List.filter_map (fun line ->
                    if blank (Source.line source line) then Some (delete_line source line) else None)
                    (List.init (after - before - 1) (fun i -> before + 1 + i))));
                [(after + 1, "imports are separated by a blank line")]
              end
              else [] in
            issue @ check rest
        | _ -> [] in
      split @ check paths

(* A method written with nothing but its name needs no parentheses after
   [by], whatever the method; a method another follows keeps them. The lines
   are code, their comments blanked. The parsed tactic rules judge every
   script, a proof step's [apply] among them. *)
let parenthesised_tactics lines =
  let name_character c =
    c = '_' || c = '.' || c = '\'' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') in
  (* Whether the parenthesis at [opening] holds one name and nothing follows. *)
  let alone line opening =
    let length = String.length line in
    let rec name_end index = if index < length && name_character line.[index] then name_end (index + 1) else index in
    let closing = name_end (opening + 1) in
    closing > opening + 1 && closing < length && line.[closing] = ')'
    && (let after = trimmed (String.sub line (closing + 1) (length - closing - 1)) in
        after = "" || after.[0] = ')' || after.[0] = ';' || after.[0] = '|') in
  let rec after_by line from =
    match Text.find ~from line "by (" with
    | Some at -> ((at = 0 || not (name_character line.[at - 1])) && alone line (at + 3)) || after_by line (at + 1)
    | None -> false in
  List.concat (List.mapi (fun i line ->
      if after_by line 0 then [i + 1, "an argument-less tactic is parenthesised"] else []) lines)

(* A reasoning step's justification goes on the next line. *)
let steps = ["have"; "show"; "hence"; "thus"; "obtain"]

let step_start line =
  let text = trimmed line in
  let words = String.split_on_char ' ' text in
  let rec strip = function
    | ("then" | "also" | "finally" | "moreover" | "ultimately") :: rest -> strip rest
    | "with" :: _ :: rest -> strip rest
    | rest -> rest in
  match strip words with
  | word :: _ ->
      let word = match String.index_opt word '?' with Some i -> String.sub word 0 i | None -> word in
      List.mem word steps
  | [] -> false

(* The position of [" word "] outside brackets and strings, if any. *)
let top_level line word =
  let needle = " " ^ word ^ " " in
  let n = String.length needle in
  let rec go i depth quoted =
    if i >= String.length line then None
    else match line.[i] with
      | '"' -> go (i + 1) depth (not quoted)
      | ('(' | '[' | '{') when not quoted -> go (i + 1) (depth + 1) quoted
      (* A bracket opened on an earlier line closes at the top level. *)
      | (')' | ']' | '}') when not quoted -> go (i + 1) (max 0 (depth - 1)) quoted
      | _ when (not quoted) && depth = 0 && i + n <= String.length line && String.sub line i n = needle -> Some i
      | _ -> go (i + 1) depth quoted in
  go 0 0 false

let same_line_justification lines =
  List.concat (List.mapi (fun i line ->
      if comment line || not (step_start line) then []
      else
        let body = line in
        if contains body "proof" || String.ends_with ~suffix:":" (String.trim body) then []
        else
          let at = match top_level body "using" with Some at -> Some at | None -> top_level body "by" in
          if at <> None && contains body " by " then [i + 1, "a step and its justification share a line"] else []) lines)

(* The right edges of fixes, assumes, shows, obtains and and line up, the
   longest keyword present two spaces from the declaration. *)
let roles = ["lemma"; "theorem"; "proposition"; "corollary"; "example"]
let clauses = ["fixes"; "assumes"; "shows"; "obtains"; "and"]

let alignment reading =
  let array = Array.of_list reading.code in
  let count = Array.length array in
  let found = ref [] in
  let i = ref 0 in
  while !i < count do
    let line = array.(!i) in
    incr i;
    if List.mem (first_word line) roles then begin
      let base = indent_of line in
      let block = ref [] in
      let j = ref !i in
      let stop = ref false in
      while !j < count && not !stop do
        let current = array.(!j) in
        let word = first_word current in
        if blank current || List.mem word ["proof"; "by"; "using"; "qed"] || List.mem word roles || documentation current
        then stop := true
        else (block := (!j + 1, current) :: !block; incr j)
      done;
      let block = List.rev !block in
      let starts_clause = List.filter (fun (_, current) -> List.mem (first_word current) clauses) block in
      let inline = match String.index_opt line ':' with
        | None -> []
        | Some colon ->
            let body = String.sub line (colon + 1) (String.length line - colon - 1) in
            List.filter (fun word -> Option.is_some (top_level (" " ^ body ^ " ") word)) clauses in
      let present = inline @ List.map (fun (_, current) -> first_word current) starts_clause in
      if List.exists (fun word -> List.mem word ["fixes"; "assumes"; "shows"; "obtains"]) present then begin
        let widest = List.fold_left (fun widest word -> max widest (String.length word)) 0 present in
        (* A clause's continuation lines move with it. *)
        let last_of number = match List.find_opt (fun (other, _) -> other > number) starts_clause with
          | Some (next, _) -> next - 1
          | None -> (match List.rev block with (final, _) :: _ -> final | [] -> number) in
        List.iter (fun (number, current) ->
            let word = first_word current in
            let expected = base + 2 + widest - String.length word in
            if indent_of current <> expected then begin
              propose reading (shift reading.source (number - 1) (last_of number - 1) (expected - indent_of current));
              found := (number, "a statement clause is not right-aligned") :: !found
            end) starts_clause
      end;
      i := !j
    end
  done;
  List.rev !found

(* Consecutive fixed groups with the same explicit type belong together, and
   each premise gets its own clause. Only compare complete one-line types. *)
let clause_layout lines =
  let mode = ref `Other and previous_type = ref None in
  List.concat (List.mapi (fun index text ->
      let line = trimmed text in
      let line =
        if not (List.mem (first_word line) roles) then line
        else begin
          mode := `Other; previous_type := None;
          match String.index_opt line ':' with
          | None -> line
          | Some colon ->
              let body = " " ^ String.sub line (colon + 1) (String.length line - colon - 1) ^ " " in
              let last = List.filter_map (top_level body) ["fixes"; "assumes"; "shows"; "obtains"; "by"; "using"]
                |> List.fold_left max (-1) in
              if last < 0 then line else trimmed (String.sub body (last + 1) (String.length body - last - 1))
        end in
      let word = first_word line in
      if word = "fixes" then (mode := `Fixes; previous_type := None)
      else if word = "assumes" then mode := `Assumes
      else if List.mem word ["shows"; "obtains"; "proof"; "by"; "using"] then mode := `Other;
      let assumption = !mode = `Assumes && List.mem word ["assumes"; "and"] in
      let fixed = !mode = `Fixes && List.mem word ["fixes"; "and"] in
      let multiple = assumption && Option.is_some (top_level line "and") in
      let fixed_on_one_line = fixed && Option.is_some (top_level line "and") in
      let repeated = if !mode = `Fixes && List.mem word ["fixes"; "and"] then
          match String.index_opt line ':' with
          | None -> previous_type := None; false
          | Some colon ->
              let ty = trimmed (String.sub line (colon + 1) (String.length line - colon - 1)) in
              if ty = "" then (previous_type := None; false)
              else let repeated = !previous_type = Some ty in previous_type := Some ty; repeated
        else false in
      (if multiple then [index + 1, "assumptions share a clause line"] else []) @
      (if fixed_on_one_line then [index + 1, "fixed groups share a clause line"] else []) @
      (if repeated then [index + 1, "consecutive fixed groups have the same type"] else [])) lines)

(* A compact declaration can put its first clauses after the colon. Inspect
   only the presented clause prefix, before the conclusion or proof. *)
let inline_clause_layout lines =
  List.concat (List.mapi (fun index text ->
      let line = trimmed text in
      if not (List.mem (first_word line) roles) then [] else
      match String.index_opt line ':' with
      | None -> []
      | Some colon ->
          let body = trimmed (String.sub line (colon + 1) (String.length line - colon - 1)) in
          let prefix = List.filter_map (top_level body) ["shows"; "obtains"; "by"; "using"]
            |> List.fold_left min (String.length body) in
          let body = String.sub body 0 prefix in
          let assumes = top_level body "assumes" in
          let fixed = match assumes with Some at -> String.sub body 0 at | None -> body in
          let assumptions = match assumes with
            | Some at -> String.sub body (at + 1) (String.length body - at - 1)
            | None -> body in
          (if first_word fixed = "fixes" && Option.is_some (top_level fixed "and")
           then [index + 1, "fixed groups share a clause line"] else []) @
          (if first_word assumptions = "assumes" && Option.is_some (top_level assumptions "and")
           then [index + 1, "assumptions share a clause line"] else [])) lines)

let declaration_conventions reading =
  List.concat (List.mapi (fun i text ->
      let line = trimmed text in
      let quoted_heading = List.exists (fun kind -> starts (kind ^ " \"") line)
          ["section"; "subsection"; "subsubsection"] in
      if not quoted_heading then [] else begin
        (* A title with no escape loses its quotes. *)
        let start = line_start reading.source i in
        let title = Array.find_opt (fun (token : Lexer.token) ->
            token.range.start >= start && token.range.start < start + String.length text
            && Option.is_some (Lexer.heading_title_text token.kind)) (tokens_of reading) in
        propose reading (Option.bind title (fun (token : Lexer.token) ->
            let written = Source.slice token.range in
            match String.index_opt written '"', String.rindex_opt written '"' with
            | Some first, Some last when first < last && not (String.contains written '\\') ->
                let replacement = String.sub written 0 first ^ String.sub written (first + 1) (last - first - 1)
                                  ^ String.sub written (last + 1) (String.length written - last - 1) in
                Some [{start = token.range.start; stop = token.range.stop; replacement}]
            | _ -> None));
        [i + 1, "a heading is quoted"]
      end) reading.code)

let header_spacing reading =
  let source = reading.source in
  let tokens = match reading.lexed with Some (tokens, _) -> Array.to_list tokens | None -> [] in
  let rec after_theory = function
    | [] -> None
    | (token : Lexer.token) :: rest ->
        if token.kind = Name "theory" then find_where token.range rest else after_theory rest
  and find_where header = function
    | [] -> None
    | (token : Lexer.token) :: rest ->
        if token.kind = Name "where" then Some (header, token.range, rest) else find_where header rest in
  match after_theory tokens with
  | None -> []
  | Some (header, range, rest) ->
      let first = (Source.position source header.start).line in
      let line = (Source.position source range.stop).line in
      let base = indent_of (Source.line source first) in
      let visible = Array.of_list reading.code in
      let continuation = ref [] in
      for index = first + 1 to min line (Array.length visible - 1) do
        let text = visible.(index) in
        if not (blank text) && first_word text <> "where" && indent_of text <= base then begin
          propose reading (reindent source index (base + 2));
          continuation := (index + 1, "a continuation is not indented inside its containing statement") :: !continuation
        end
      done;
      let next = match rest with (token : Lexer.token) :: _ -> Some token | [] -> None in
      let same_line = match next with
        | Some token -> (Source.position source token.range.start).line = line
        | None -> false in
      List.rev !continuation @ (match same_line, List.nth_opt reading.raw (line + 1) with
       | false, Some next when blank next -> []
       | _ ->
           propose reading (match next with
             | Some token when same_line -> break_before ~blank:true source token.range.start base
             | _ when line + 1 < List.length reading.raw -> Some [blank_before source (line + 1)]
             | _ -> None);
           [line + 2, "the theory header is not followed by a blank line"])

(* A rule is a small check over one reading of the source. Add a rule here
   after defining its check; the shared runner orders and deduplicates
   diagnostics. The library regression retains the established subset while
   new rules are adopted in existing sources. *)
(* Whether a documentation line may hold LaTeX or TikZ written outside a
   fence, whose words are syntax and keep their spelling, as [\color{gray}],
   [fill=gray] and [[anchor=center]] do: a backslash, an equals sign, a
   brace, or square brackets that do not enclose a link's text. *)
let latex_like line =
  let length = String.length line in
  let rec go index =
    index < length
    && (match line.[index] with
        | '\\' | '=' | '{' | '}' -> true
        | '[' ->
            (match String.index_from_opt line index ']' with
             | Some close -> not (close + 1 < length && line.[close + 1] = '(') || go (index + 1)
             | None -> true)
        | _ -> go (index + 1)) in
  go 0

(* The words of documentation prose spelt the American way, each with its
   offset in the text, the word and its British spelling: the words outside
   code spans and code blocks, mathematics between dollars, link targets and
   addresses, and lines that may hold LaTeX or TikZ ({!latex_like}), and
   not joined to digits, underscores or dots, as the parts of a name are. *)
let american_words text =
  let length = String.length text in
  let letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  let joined c = letter c || (c >= '0' && c <= '9') || c = '_' || c = '.' in
  (* The offset just past the next [closing] from [from] on its line, or the
     line's end. *)
  let past closing from =
    let rec go index =
      if index >= length || text.[index] = '\n' then index
      else if index + String.length closing <= length && String.sub text index (String.length closing) = closing
      then index + String.length closing
      else go (index + 1) in
    go from in
  let line_end from = past "\n" from in
  let found = ref [] in
  let rec scan index ~fenced ~display =
    if index >= length then ()
    else
      let at_line_start = index = 0 || text.[index - 1] = '\n' in
      if at_line_start then
        (* A documentation line is read after its slashes. *)
        let content = let stop = line_end index in String.trim (String.sub text index (stop - index)) in
        let body = if String.starts_with ~prefix:"///" content then String.trim (String.sub content 3 (String.length content - 3)) else content in
        if String.starts_with ~prefix:"```" body || String.starts_with ~prefix:"~~~" body then
          scan (line_end index + 1) ~fenced:(not fenced) ~display
        else if fenced then scan (line_end index + 1) ~fenced ~display
        else if display then
          (match String.index_from_opt text index '$' with
           | Some at when at + 1 < length && text.[at + 1] = '$' && at < line_end index ->
               scan (at + 2) ~fenced ~display:false
           | _ -> scan (line_end index + 1) ~fenced ~display)
        else if latex_like body then
          (* A display opened or closed on the line is still followed. *)
          let rec count from n = match String.index_from_opt body from '$' with
            | Some at when at + 1 < String.length body && body.[at + 1] = '$' -> count (at + 2) (n + 1)
            | Some at -> count (at + 1) n
            | None -> n in
          scan (line_end index + 1) ~fenced ~display:(count 0 0 mod 2 = 1)
        else
          let slashes = match String.index_from_opt text index '/' with
            | Some at when at < line_end index && String.starts_with ~prefix:"///" (String.sub text at (length - at)) -> at + 3
            | _ -> index in
          words slashes ~fenced ~display
      else words index ~fenced ~display
  and words index ~fenced ~display =
    if index >= length then ()
    else match text.[index] with
      | '\n' -> scan (index + 1) ~fenced ~display
      | '`' ->
          let rec run stop = if stop < length && text.[stop] = '`' then run (stop + 1) else stop in
          let stop = run index in
          words (past (String.sub text index (stop - index)) stop) ~fenced ~display
      | '$' when index + 1 < length && text.[index + 1] = '$' ->
          let stop = past "$$" (index + 2) in
          if stop >= length || text.[stop - 1] <> '$' then scan (line_end index + 1) ~fenced ~display:true
          else words stop ~fenced ~display
      | '$' -> words (past "$" (index + 1)) ~fenced ~display
      | ']' when index + 1 < length && text.[index + 1] = '(' -> words (past ")" (index + 2)) ~fenced ~display
      | '<' -> words (past ">" (index + 1)) ~fenced ~display
      | c when letter c && (index = 0 || not (joined text.[index - 1])) ->
          let rec stop at = if at < length && letter text.[at] then stop (at + 1) else at in
          let last = stop index in
          let word = String.sub text index (last - index) in
          if not (last < length && joined text.[last] && not (text.[last] = '.' && (last + 1 >= length || not (letter text.[last + 1]))))
             && not (String.starts_with ~prefix:"://" (String.sub text last (length - last)))
          then Option.iter (fun british -> found := (index, word, british) :: !found) (Word_conventions.british word);
          words last ~fenced ~display
      | c when letter c ->
          let rec stop at = if at < length && joined text.[at] && text.[at] <> '.' then stop (at + 1) else at in
          words (stop index) ~fenced ~display
      | _ -> words (index + 1) ~fenced ~display in
  scan 0 ~fenced:false ~display:false;
  List.rev !found

(* The lower-case words of documentation prose spelt the American way. A
   capitalised one may be a name, as Gray's code is, and is left. *)
let lower_american text =
  List.filter (fun (_, word, _) -> Char.lowercase_ascii word.[0] = word.[0]) (american_words text)

(* The documentation blocks of a reading: each run of documentation
   tokens with only layout between them, as the range from the first to the
   last, so that a code fence opened on one line closes on another. *)
let documentation_blocks reading =
  let source = reading.source in
  Array.fold_right (fun (token : Lexer.token) blocks ->
      if not (Lexer.is_documentation token.kind) then None :: blocks
      else match blocks with
        | Some (range : Source.range) :: rest
          when String.trim (Source.slice (Source.range source token.range.stop range.start)) = "" ->
            Some (Source.range source token.range.start range.stop) :: rest
        | _ -> Some token.range :: blocks) (tokens_of reading) []
  |> List.filter_map Fun.id

(* Documentation is spelt the British way. *)
let british_documentation reading =
  let source = reading.source in
  documentation_blocks reading |> List.concat_map (fun (block : Source.range) ->
      List.map (fun (offset, word, british) ->
          let start = block.start + offset in
          propose reading (Some [{start; stop = start + String.length word; replacement = british}]);
          line_of source start + 1,
          Printf.sprintf "documentation spells %s the American way; write %s" word british)
        (lower_american (Source.slice block)))

(* Each documentation token's spelling once its block is respelt, by the
   token's start, kept for the last reading asked about. *)
let respellings =
  let last = Domain.DLS.new_key (fun () -> None) in
  fun reading ->
    match Domain.DLS.get last with
    | Some (source, table) when source == reading.source -> table
    | Some _ | None ->
        let table = Hashtbl.create 64 in
        List.iter (fun (block : Source.range) ->
            let found = List.map (fun (offset, word, british) -> block.start + offset, word, british)
                (lower_american (Source.slice block)) in
            List.iter (fun (token : Lexer.token) ->
                if Lexer.is_documentation token.kind then
                  let spelling = Lexer.spelling token in
                  let buffer = Buffer.create (String.length spelling) in
                  let position = List.fold_left (fun position (start, word, british) ->
                      if start < token.range.start || start >= token.range.stop then position
                      else (
                        Buffer.add_string buffer (String.sub spelling position (start - token.range.start - position));
                        Buffer.add_string buffer british;
                        start - token.range.start + String.length word)) 0 found in
                  Buffer.add_string buffer (String.sub spelling position (String.length spelling - position));
                  Hashtbl.replace table token.range.start (Buffer.contents buffer))
              (tokens_in reading block)) (documentation_blocks reading);
        Domain.DLS.set last (Some (reading.source, table));
        table

(* A qualifier of three or more components, as [Sets.ZFC.Pairs] in
   [Sets.ZFC.Pairs.pair], written three times or more outside imports: an
   [open import] or an alias would write it once. Reported at its first
   use; which to choose is a judgement. Each is given with the line of its
   first use and the number of its uses. *)
let qualifier_uses source tokens =
  let counts = Hashtbl.create 16 and first = Hashtbl.create 16 and order = ref [] in
  Array.iter (fun (token : Lexer.token) ->
      match Lexer.name_text token.kind with
      | Some name ->
          let line = Source.line source (line_of source token.range.start) in
          let opening = first_word (trimmed line) in
          let components = String.split_on_char '.' name in
          if List.length components >= 4 && not (List.mem opening ["import"; "theory"; "open"]) then begin
            let qualifier = String.concat "." (List.filteri (fun index _ -> index < List.length components - 1) components) in
            if not (Hashtbl.mem counts qualifier) then begin
              order := qualifier :: !order;
              Hashtbl.replace first qualifier (line_of source token.range.start + 1)
            end;
            Hashtbl.replace counts qualifier (1 + Option.value ~default:0 (Hashtbl.find_opt counts qualifier))
          end
      | None -> ()) tokens;
  List.filter_map (fun qualifier ->
      let count = Hashtbl.find counts qualifier in
      if count < 3 then None
      else Some (Hashtbl.find first qualifier,
                 Printf.sprintf "the qualifier %s is written three times or more; open its namespace or give it an alias" qualifier,
                 count))
    (List.rev !order)

let repeated_qualifiers reading =
  List.map (fun (line, message, _) -> line, message) (qualifier_uses reading.source (tokens_of reading))

let whole_text_measures text =
  let source = Source.make ~uri:"style" ~version:0 text in
  match Lexer.scan_theory (Source.whole source) with
  | tokens -> List.map (fun (_, message, count) -> message, count) (qualifier_uses source tokens)
  | exception Lexer.Error _ -> []

type line_rule = { name : string; legacy : bool; run : reading -> (int * string) list }

let code_rule rule reading = rule reading.code

let line_rules = [
  {name = "spacing"; legacy = true; run = spacing};
  {name = "documentation spacing"; legacy = true; run = (fun reading -> documentation_spacing reading reading.code reading.code)};
  {name = "documentation spacing after comments"; legacy = false;
   run = (fun reading -> documentation_spacing reading reading.raw reading.code)};
  {name = "detached documentation"; legacy = false; run = detached_documentation};
  {name = "British documentation"; legacy = false; run = british_documentation};
  {name = "repeated qualifiers"; legacy = false; run = repeated_qualifiers};
  {name = "imports"; legacy = true; run = imports};
  {name = "import layout"; legacy = false; run = import_layout};
  {name = "bare tactics"; legacy = true; run = code_rule parenthesised_tactics};
  {name = "step justification"; legacy = true; run = code_rule same_line_justification};
  {name = "statement alignment"; legacy = true; run = alignment};
  {name = "header spacing"; legacy = false; run = header_spacing};
  {name = "declaration conventions"; legacy = false; run = declaration_conventions};
  {name = "clause layout"; legacy = false; run = code_rule clause_layout};
  {name = "inline clause layout"; legacy = false; run = code_rule inline_clause_layout};
]

let line_rule_names = List.map (fun rule -> rule.name) line_rules

let run_lines ~legacy reading =
  line_rules
  |> List.filter (fun rule -> not legacy || rule.legacy)
  |> List.concat_map (fun rule -> rule.run reading)
  |> List.sort_uniq compare

let check_text text = run_lines ~legacy:true (read text)

(* Command rules share the scope walk. Each receives the command's enclosing
   scope and documentation exemption; it need not manage traversal state. *)
type command_context = {
  reading : reading;
  command : Theory_syntax.command;
  tokens : Lexer.token array;
  previous : Theory_syntax.command option;
  header_import : Source.range option;
  scope_indent : int option;
  exempt : bool;
}
type command_rule = { name : string; run : command_context -> (Source.range * string) list }

let documentation_checks ?(reading : reading option) declaration block =
  let span = Documentation.span block in
  let source = span.source in
  let first = (Source.position source span.start).line and last = (Source.position source span.stop).line in
  let expected = indent_of (Source.line source (Source.position source declaration.Source.start).line) in
  let issues = ref [] in
  for line = first to last do
    let text = Source.line source line in
    if documentation text && indent_of text <> expected then
      let start = Source.offset source {line; character = 0} in
      Option.iter (fun reading -> propose reading (reindent source line expected)) reading;
      issues := (Source.range source start start, "documentation is not aligned with its declaration") :: !issues
  done;
  let empty =
    if not (Documentation.has_content block) then [span, "documentation is empty"] else [] in
  empty @ List.rev !issues

let command_documentation_checks ?reading (command : Theory_syntax.command) =
  match command.documentation with
  | None -> []
  | Some block -> documentation_checks ?reading command.range block

(* A pragma is on its own line when no other token of the theory, whose
   [tokens] are given, shares a line with it: only comments may. *)
let pragma_placement ?reading tokens pragmas =
  List.filter_map (fun (pragma : Pragma.t) ->
      let range = pragma.range in
      let source = range.Source.source in
      let first = (Source.position source range.start).line in
      let last = (Source.position source range.stop).line in
      let line_start = Source.offset source {line = first; character = 0} in
      let line_stop = line_start + String.length (Source.line source first) in
      let beside (token : Lexer.token) =
        token.range.start < line_stop && token.range.stop > line_start
        && (token.range.stop <= range.start || token.range.start >= range.stop) in
      if first = last && not (Array.exists beside tokens) then None
      else begin
        (* What shares its line moves to lines of its own, at its indentation. *)
        Option.iter (fun reading ->
            let column = indent_of (Source.line source first) in
            if not (first_on_line source range.start) then propose reading (break_before source range.start column);
            Option.iter (fun (next : Lexer.token) ->
                if line_of source next.range.start = last then
                  propose reading (break_before source next.range.start column))
              (token_from reading range.stop)) reading;
        Some (range, "a documentation exemption is not on its own line")
      end) pragmas

let bundle_indentation reading range declarations =
  let source = range.Source.source in
  let line range = (Source.position source range.Source.start).line in
  let base = indent_of (Source.line source (line range)) in
  let body = List.filter_map (fun declaration ->
      let indent = indent_of (Source.line source (line declaration)) in
      if indent <> base + 2 then begin
        propose reading (shift_range declaration (base + 2 - indent));
        Some (declaration, "a bundle declaration is not indented two spaces inside its bundle")
      end
      else None) declarations in
  let finish = (Source.position source range.stop).line in
  let text = Source.line source finish in
  if starts "end" (trimmed text) && indent_of text <> base then
    let start = Source.offset source {line = finish; character = 0} in
    propose reading (reindent source finish base);
    body @ [Source.range source start start, "end is not aligned with its bundle"]
  else body

let conclusion_bindings statement =
  let rec equational = function
    | [] -> false
    | (token : Lexer.token) :: rest ->
        (match Lexer.spelling token with
         | "=" -> true
         | "←" | "in" -> false
         | _ -> equational rest) in
  let rec scan in_conclusion = function
    | [] -> []
    | (token : Lexer.token) :: rest ->
        (match Lexer.name_text token.kind with
         | Some ("shows" | "obtains") -> scan true rest
         | Some ("fixes" | "assumes") -> scan false rest
         | Some "let" when in_conclusion && equational rest ->
             (token.range, "a theorem conclusion contains a let binding") :: scan in_conclusion rest
         | _ -> scan in_conclusion rest) in
  scan false (Lexer.scan statement |> Array.to_list)

let field_comma_layout range =
  let source = range.Source.source in
  let rec scan brackets previous = function
    | [] -> []
    | (token : Lexer.token) :: rest ->
        let spelling = Lexer.spelling token in
        let issue = match spelling, brackets, previous, rest with
          | ",", [], _, (next : Lexer.token) :: _
              when (Source.position source token.range.stop).line =
                   (Source.position source next.range.start).line ->
              [token.range, "a field separator comma does not finish the preceding field line"]
          | ",", [], Some prior, _
              when (Source.position source prior.Source.stop).line <>
                   (Source.position source token.range.start).line ->
              [token.range, "a field separator comma does not finish the preceding field line"]
          | _ -> [] in
        let brackets = match Keywords.bracket brackets spelling with
          | Opens closing -> closing :: brackets
          | Closes -> (match brackets with _ :: tail -> tail | [] -> [])
          | Plain -> brackets in
        issue @ scan brackets (Some token.range) rest in
  scan [] None (Lexer.scan_theory range |> Array.to_list)

(* The fixed groups of a [fixes] clause, each with the [and] before it, read
   up to the first of [stops] outside brackets, and the tokens from there. *)
let fixed_groups stops tokens =
  let rec collect brackets separator current groups = function
    | [] -> List.rev ((separator, List.rev current) :: groups), []
    | (token : Lexer.token) :: rest as remaining ->
        let spelling = Lexer.spelling token in
        let qualified = match current with
          | prior :: _ -> Lexer.spelling prior = "."
          | [] -> false in
        if brackets = [] && not qualified && List.mem spelling ("and" :: stops) then
          let groups = (separator, List.rev current) :: groups in
          if spelling = "and" then collect [] (Some token) [] groups rest
          else List.rev groups, remaining
        else
          let brackets = match Keywords.bracket brackets spelling with
            | Opens closing -> closing :: brackets
            | Closes -> (match brackets with _ :: tail -> tail | [] -> [])
            | Plain -> brackets in
          collect brackets separator (token :: current) groups rest in
  collect [] None [] [] tokens

(* A fixed group's names and the spellings of its type, if it has one. *)
let fixed_names_and_type group =
  let rec split names = function
    | [] -> List.rev names, None
    | (token : Lexer.token) :: rest when Lexer.spelling token = ":" -> List.rev names, Some rest
    | token :: rest -> split (token :: names) rest in
  split [] group

let statement_fixed_groups reading statement =
  let source = statement.Source.source in
  match Array.to_list (Lexer.scan statement) with
  | (first : Lexer.token) :: rest when Lexer.spelling first = "fixes" ->
      let groups, _ = fixed_groups ["assumes"; "shows"; "obtains"] rest in
      let rec check previous = function
        | [] -> []
        | (separator, group) :: rest ->
            let shared = match separator, previous with
              | Some (token : Lexer.token), Some (_, (prior : Lexer.token list)) when prior <> [] ->
                  let last = List.nth prior (List.length prior - 1) in
                  if (Source.position source last.range.stop).line = (Source.position source token.range.start).line
                  then begin
                    propose reading (break_clause reading token.range.start ["fixes"]);
                    [token.range, "fixed groups share a clause line"]
                  end else []
              | _ -> [] in
            let names, kind = fixed_names_and_type group in
            let repeated = match previous, kind, names with
              | Some (Some earlier, (prior : Lexer.token list)), Some ((first_type : Lexer.token) :: _ as kind), (first_name : Lexer.token) :: _
                  when List.map Lexer.spelling earlier = List.map Lexer.spelling kind ->
                  (* The groups merge: [x : A and y : A] is [x y : A]. *)
                  let prior_names, _ = fixed_names_and_type prior in
                  (match List.rev prior_names with
                   | (last : Lexer.token) :: _ ->
                       propose reading (Some [{start = last.range.stop; stop = first_name.range.start; replacement = " "}])
                   | [] -> ());
                  [first_type.range, "consecutive fixed groups have the same type"]
              | _ -> [] in
            shared @ repeated @ check (Some (kind, group)) rest in
      check None groups
  | _ -> []

let ranges_share_line first second =
  (Source.position first.Source.source first.stop).line =
  (Source.position second.Source.source second.start).line

let token_spellings range = Lexer.scan range |> Array.to_list |> List.map Lexer.spelling

let obtained_group_layout (case : Parser.obtained_case) =
  let rec groups = function
    | (first : Parser.obtained_group) :: ((second : Parser.obtained_group) :: _ as rest) ->
        let separator = Option.value ~default:second.range second.separator in
        (if ranges_share_line first.range separator then [separator, "fixed groups share a clause line"] else []) @
        (match first.annotation, second.annotation with
         | Some a, Some b when token_spellings a = token_spellings b ->
             [second.range, "consecutive fixed groups have the same type"]
         | _ -> []) @ groups rest
    | _ -> [] in
  groups case.groups

let obtained_fact_layout (case : Parser.obtained_case) =
  let rec facts = function
    | (first : Parser.obtained_fact) :: ((second : Parser.obtained_fact) :: _ as rest) ->
        let separator = Option.value ~default:second.range second.separator in
        (if ranges_share_line first.range separator then [separator, "obtained facts share a clause line"] else []) @ facts rest
    | _ -> [] in
  facts case.facts

type obtained_rule = { name : string; run : Parser.obtained_case -> (Source.range * string) list }

let obtained_rules = [
  {name = "witness group layout"; run = obtained_group_layout};
  {name = "witness fact layout"; run = obtained_fact_layout};
]

let obtained_rule_names = List.map (fun (rule : obtained_rule) -> rule.name) obtained_rules

let obtained_layout cases =
  List.concat_map (fun case ->
      List.concat_map (fun (rule : obtained_rule) -> rule.run case) obtained_rules) cases

let shared_clause_line first second =
  let source = first.Source.source in
  let between = Source.range source first.stop second.Source.start in
  let separator = Lexer.scan between |> Array.to_list |> List.find_opt (fun (token : Lexer.token) ->
      token.kind = Name "and") in
  let start = match separator with Some token -> token.range.start | None -> second.start in
  (Source.position source first.stop).line = (Source.position source start).line

let statement_assumption_layout reading statement =
  let tokens = Lexer.scan statement in
  let count = Array.length tokens in
  let spelling index = if index < count then Some (Lexer.spelling tokens.(index)) else None in
  let stop_header ~arms:_ index =
    List.mem (spelling index) [Some "assumes"; Some "shows"; Some "obtains"] &&
    (index = 0 || spelling (index - 1) <> Some ".") in
  let start = match Fragment.scan ~spelling ~stop:stop_header 0 with
    | Stopped index when spelling index = Some "assumes" -> Some (index + 1)
    | Stopped _ | Unclosed _ | Unexpected _ -> None in
  match start with
  | None -> []
  | Some first ->
      let stop ~arms:_ index =
        List.mem (spelling index) [Some "shows"; Some "obtains"] &&
        (index = first || spelling (index - 1) <> Some ".") in
      (match Fragment.scan ~spelling ~stop first with
       | Stopped last when first < last ->
           let range = Source.range statement.source tokens.(first).range.start tokens.(last - 1).range.stop in
           (match Proof_statement.parse range with
            | Error _ -> []
            | Ok claim ->
                let rec check = function
                  | (_, first) :: ((_, second) :: _ as rest) ->
                      let issue =
                        if shared_clause_line first second then begin
                          propose reading (Option.bind (separator reading first second) (fun (token : Lexer.token) ->
                              break_clause reading token.range.start ["assumes"]));
                          [second, "assumptions share a clause line"]
                        end
                        else [] in
                      issue @ check rest
                  | _ -> [] in
                check claim.conclusions)
       | Stopped _ | Unclosed _ | Unexpected _ -> [])

let locale_clause_alignment reading (command : Theory_syntax.command) context =
  let source = command.range.source in
  let base = indent_of (Source.line source (Source.position source command.range.start).line) in
  let header_line = (Source.position source command.range.start).line in
  let tokens = Lexer.scan context in
  let count = Array.length tokens in
  let spelling index = if index < count then Some (Lexer.spelling tokens.(index)) else None in
  let stop ~arms:_ index =
    List.mem (spelling index) [Some "and"; Some "assumes"] &&
    (index = 0 || spelling (index - 1) <> Some ".") in
  let rec clauses index result =
    if index >= count then List.rev result
    else if not (List.mem (spelling index) [Some "fixes"; Some "assumes"; Some "and"]) then List.rev result
    else
      let result = tokens.(index) :: result in
      match Fragment.scan ~spelling ~stop (index + 1) with
      | Stopped next when next > index -> clauses next result
      | Stopped _ | Unclosed _ | Unexpected _ -> List.rev result in
  let clauses = clauses 0 [] in
  let widest = List.fold_left (fun width (token : Lexer.token) ->
      max width (String.length (Lexer.spelling token))) 0 clauses in
  let lines = List.map (fun (token : Lexer.token) -> line_of source token.range.start) clauses in
  let last_line = line_of source context.stop in
  (* The right edges line up two spaces inside the declaration, or, where
     the first clause follows a parent on its line, as in [+ fixes], with it. *)
  let edge = match clauses with
    | (first : Lexer.token) :: _ when line_of source first.range.start <> header_line
                                     && not (first_on_line source first.range.start) ->
        (Source.position source first.range.start).character + String.length (Lexer.spelling first)
    | _ -> base + 2 + widest in
  List.filter_map (fun (token : Lexer.token) ->
      let position = Source.position source token.range.start in
      let expected = edge - String.length (Lexer.spelling token) in
      if position.line = header_line || position.character = expected then None
      else begin
        (* A clause's continuation lines move with it. *)
        let last = match List.find_opt (fun line -> line > position.line) lines with
          | Some next -> next - 1 | None -> last_line in
        if first_on_line source token.range.start then
          propose reading (shift source position.line last (expected - indent_of (Source.line source position.line)));
        Some (token.range, "a locale clause is not right-aligned")
      end) clauses

let declaration_separation reading (previous : Theory_syntax.command option) (command : Theory_syntax.command) =
  match previous with
  | None -> []
  | Some _ when closes_scope command -> []
  | Some previous when opens_scope previous -> []
  | Some previous when is_import previous && is_import command -> []
  | Some previous ->
      let start = Theory_syntax.extent command in
      let source = start.source in
      let first = (Source.position source start.start).line in
      let last = (Source.position source previous.range.stop).line in
      let rec blank_between line = line < first && (blank (Source.line source line) || blank_between (line + 1)) in
      if first <= last || not (blank_between (last + 1)) then begin
        propose reading (if first <= last then
            break_before ~blank:true source start.start
              (indent_of (Source.line source (line_of source previous.range.start)))
          else Some [blank_before source first]);
        [command.range, "the declaration is not separated from the preceding element by a blank line"]
      end
      else []

(* A lemma's assumptions, each with its label, [""] for none, and where its
   statement is written; [None] when they cannot be read apart. *)
let lemma_assumptions statement =
  let tokens = Lexer.scan statement in
  let count = Array.length tokens in
  let spelling index = if index < count then Some (Lexer.spelling tokens.(index)) else None in
  let stop_at words ~arms:_ index =
    List.mem (spelling index) (List.map Option.some words) && (index = 0 || spelling (index - 1) <> Some ".") in
  match Fragment.scan ~spelling ~stop:(stop_at ["assumes"; "shows"; "obtains"]) 0 with
  | Stopped index when spelling index = Some "assumes" ->
      let first = index + 1 in
      (match Fragment.scan ~spelling ~stop:(stop_at ["shows"; "obtains"]) first with
       | Stopped last when first < last ->
           let range = Source.range statement.source tokens.(first).range.start tokens.(last - 1).range.stop in
           (match Proof_statement.parse range with
            | Ok {conclusions; assumptions = []; parameters = []} -> Some conclusions
            | Ok _ | Error _ -> None)
       | Stopped _ | Unclosed _ | Unexpected _ -> None)
  | Stopped _ | Unclosed _ | Unexpected _ -> Some []

(* The one conclusion a claim states, without its label: a lemma's after
   [shows], or a local claim's; [None] for several, for [obtains], for a
   local claim with [if] or [for] clauses, whose goal the proof sees
   differently, and for a lemma's implication, whose premises may become
   assumptions. *)
let sole_conclusion range =
  match Proof_statement.parse range with
  | Ok {conclusions = [(_, conclusion)]; assumptions = []; parameters = []} -> Some conclusion
  | Ok _ | Error _ -> None

let lemma_conclusion (statement : Source.range) =
  let tokens = Lexer.scan statement in
  let count = Array.length tokens in
  let spelling index = if index < count then Some (Lexer.spelling tokens.(index)) else None in
  let stop ~arms:_ index =
    List.mem (spelling index) [Some "shows"; Some "obtains"] && (index = 0 || spelling (index - 1) <> Some ".") in
  match Fragment.scan ~spelling ~stop 0 with
  | Stopped index when spelling index = Some "shows" && index + 1 < count
                       && not (Array.exists (fun token -> List.mem (Lexer.spelling token) ["⇒"; "==>"]) tokens) ->
      sole_conclusion (Source.range statement.source tokens.(index + 1).range.start statement.stop)
  | Stopped _ | Unclosed _ | Unexpected _ -> None

(* A statement on one line, its runs of whitespace single spaces; [None]
   where a comment or a line break inside a literal would not survive. *)
let one_line (range : Source.range) =
  let text = Source.slice range in
  if Text.contains text "//" || Text.contains text "/*" || Text.contains text "\"" then None
  else Some (String.concat " " (List.filter (( <> ) "") (String.split_on_char ' '
      (String.map (fun c -> if c = '\n' || c = '\t' || c = '\r' then ' ' else c) text))))

(* Each positional citation [assms(n)] of a lemma's own assumption in its
   proof, with what cites the assumption instead: its label when it has one
   that the proof does not bind again, [assms] when it is the lemma's only
   one, and otherwise its statement, as [‹0 < n›]. [None] says no citation
   is determined: [n] names no assumption, its statement does not fit on a
   line, or an attribute follows, which a statement citation in a method's
   argument cannot take, here or at another citation of the same position. *)
let positional_citations reading (lemma : Theory_syntax.lemma) =
  let proof = lemma.proof.range in
  let tokens = Array.of_list (tokens_in reading proof) in
  let count = Array.length tokens in
  let spelling index = if index < count then Lexer.spelling tokens.(index) else "" in
  let bound label = Array.exists (fun index -> spelling index = label && spelling (index + 1) = ":")
      (Array.init count Fun.id) in
  let assumptions = lazy (lemma_assumptions lemma.statement) in
  List.filter_map (fun index ->
      if spelling index = "assms" && spelling (index + 1) = "(" && spelling (index + 3) = ")"
         && tokens.(index).range.stop = tokens.(index + 1).range.start
         && (index = 0 || spelling (index - 1) <> ".") then
        let site = Source.range proof.source tokens.(index).range.start tokens.(index + 3).range.stop in
        let citation = match int_of_string_opt (spelling (index + 2)), Lazy.force assumptions with
          | Some position, Some assumptions when position >= 1 && position <= List.length assumptions ->
              let label, statement = List.nth assumptions (position - 1) in
              if label <> "" && not (bound label) then Some label
              else if List.length assumptions = 1 && not (bound "assms") then Some "assms"
              (* A method's argument does not read a statement citation
                 that an attribute follows. *)
              else if spelling (index + 4) = "[" then None
              else Option.map (fun text -> "‹" ^ text ^ "›") (one_line statement)
          | _ -> None in
        Some (site, citation)
      else None) (List.init count Fun.id)
  (* A position is cited one way throughout or not replaced at all, since
     the check of the fixed theory reads each citation by its text. *)
  |> fun sites -> List.map (fun ((site : Source.range), citation) ->
      let text = Source.slice site in
      if List.exists (fun ((other : Source.range), found) -> Source.slice other = text && found = None) sites
      then site, None else site, citation) sites

(* The words that write a citation, as the lexer spells them. *)
let citation_words text =
  let source = Source.make ~uri:"citation" ~version:0 text in
  List.map Lexer.spelling (Array.to_list (Lexer.scan (Source.whole source)))

(* The operators that bind more tightly than [⇒], which a premise or the
   conclusion of an implication may hold outside brackets without changing
   how the implication reads once its premises become assumptions. *)
let tighter_than_implication = [
  "="; "≠"; "<"; "≤"; ">"; "≥"; "∈"; "∉"; "⊆"; "⊂"; "⊇"; "⊃"; "∧"; "∨"; "¬"; "+"; "-"; "*"; "⋅"; "×"; "/";
  "^"; "∘"; "∣"; "≡"; "∪"; "∩"; "@"; "#"; "!"; "′"; "'"; "⁻¹"; "²"; "³"; "≈"; "≅"; "≃"; "∼"; "⊑"; "⊏";
]

(* A premise in a conclusion that quantifies nothing: a lemma that [shows
   A ⇒ B] alone, unlabelled, outside an [obtains] statement, whose premises
   [A] and conclusion [B] are written with names, numerals, brackets and
   operators that bind more tightly than [⇒]. *)
type premises = {
  shows : Lexer.token;
  stated : Source.range list;  (** The premises, in order. *)
  conclusion : Source.range;
      (** What follows the last [⇒], within the brackets that enclose it
          whole, when no [⇒] stands within them outside further brackets:
          once the premises are assumptions, they enclose nothing. *)
  closing : Source.range option;  (** Those brackets' closing one. *)
  assumed : int;  (** How many assumptions the lemma already has. *)
}

let premises_in reading (lemma : Theory_syntax.lemma) =
  let tokens = Array.of_list (tokens_in reading lemma.statement) in
  let count = Array.length tokens in
  let spelling index = if index < count then Some (Lexer.spelling tokens.(index)) else None in
  let stop ~arms:_ index =
    List.mem (spelling index) [Some "shows"; Some "obtains"] && (index = 0 || spelling (index - 1) <> Some ".") in
  match Fragment.scan ~spelling ~stop 0, lemma_assumptions lemma.statement with
  | Stopped index, Some assumptions when spelling index = Some "shows" && index + 1 < count ->
      let body = Array.sub tokens (index + 1) (count - index - 1) |> Array.to_list in
      (* The tokens outside brackets, which must all be plain, and the
         arrows among them. *)
      let rec outside brackets = function
        | [] -> Some []
        | (token : Lexer.token) :: rest ->
            let word = Lexer.spelling token in
            let inside = brackets <> [] in
            let brackets' = match Keywords.bracket brackets word with
              | Opens closing -> Some (closing :: brackets)
              | Closes -> (match brackets with _ :: tail -> Some tail | [] -> None)
              | Plain -> Some brackets in
            match brackets' with
            | None -> None
            | Some brackets' ->
                let plain = inside || brackets' <> brackets
                            || Option.is_some (Lexer.name_text token.kind) && not (List.mem word Keywords.commands)
                               && not (List.mem word ["if"; "then"; "else"; "let"; "in"; "case"; "of"; "and"; "λ"])
                            || Option.is_some (Lexer.numeral_text token.kind)
                            || List.mem word ("⇒" :: "==>" :: tighter_than_implication) in
                if not plain then None
                else Option.map (fun more -> if not inside && List.mem word ["⇒"; "==>"] then token :: more else more)
                    (outside brackets' rest) in
      (match outside [] body with
       | Some (_ :: _ as arrows) ->
           let source = lemma.statement.source in
           let starts = (List.hd body).Lexer.range.start :: List.map (fun (arrow : Lexer.token) -> arrow.range.stop) arrows in
           let stops = List.map (fun (arrow : Lexer.token) -> arrow.range.start) arrows @ [lemma.statement.stop] in
           let pieces = List.map2 (fun start stop ->
               (* Trim the spaces around each piece to its tokens. *)
               let inner = List.filter (fun (token : Lexer.token) -> token.range.start >= start && token.range.stop <= stop) body in
               match inner, List.rev inner with
               | first :: _, last :: _ -> Some (Source.range source first.range.start last.range.stop)
               | _ -> None) starts stops in
           if List.exists Option.is_none pieces then None
           else
             let pieces = List.map Option.get pieces in
             let stated = List.filteri (fun index _ -> index < List.length pieces - 1) pieces in
             let conclusion = List.nth pieces (List.length pieces - 1) in
             let within = List.filter (fun (token : Lexer.token) ->
                 token.range.start >= conclusion.start && token.range.stop <= conclusion.stop) body in
             (* Brackets enclosing the conclusion whole: the first token
                opens them and the last closes them, and no [⇒] stands
                between them outside further brackets. *)
             let rec enclosed stack arrow = function
               | [] -> false
               | (token : Lexer.token) :: rest ->
                   let word = Lexer.spelling token in
                   let stack = match Keywords.bracket stack word with
                     | Opens closing -> closing :: stack
                     | Closes -> (match stack with _ :: outer -> outer | [] -> [])
                     | Plain -> stack in
                   if rest = [] then stack = [] && not arrow
                   else stack <> [] && enclosed stack (arrow || (List.length stack = 1 && List.mem word ["⇒"; "==>"])) rest in
             let conclusion, closing = match within, List.rev within with
               | (first : Lexer.token) :: (second : Lexer.token) :: _, (last : Lexer.token) :: (before : Lexer.token) :: _
                 when Lexer.spelling first = "(" && Lexer.spelling last = ")" && enclosed [] false within ->
                   Source.range source second.range.start before.range.stop, Some last.range
               | _ -> conclusion, None in
             Some {shows = tokens.(index); stated; conclusion; closing; assumed = List.length assumptions}
       | Some [] | None -> None)
  | (Stopped _ | Unclosed _ | Unexpected _), _ -> None

(* What the proof cites for the premises become assumptions: [assms] when
   they are the lemma's only assumptions, otherwise each statement. *)
let premise_citation premises =
  if premises.assumed = 0 then Some "assms"
  else
    let cited = List.map one_line premises.stated in
    if List.exists Option.is_none cited then None
    else Some (String.concat " " (List.map (fun text -> "‹" ^ Option.get text ^ "›") cited))

(* The edits that make the premises assumptions, one [and] clause each
   after those the lemma has, or [assumes] first, and chain them into the
   proof with [using]. *)
let premise_edits reading (lemma : Theory_syntax.lemma) premises =
  let source = reading.source in
  let indent = String.make (column source premises.shows.range.start) ' ' in
  let texts = List.map one_line premises.stated in
  match premise_citation premises with
  | Some citation when List.for_all Option.is_some texts ->
      let clauses = List.mapi (fun index text ->
          (if index = 0 && premises.assumed = 0 then "assumes " else "and ") ^ Option.get text ^ "\n" ^ indent) texts in
      let insert = {start = premises.shows.range.start; stop = premises.shows.range.start; replacement = String.concat "" clauses} in
      let remove = {start = (List.hd premises.stated).start; stop = premises.conclusion.start; replacement = ""} in
      let unbracket = Option.to_list (Option.map (fun (closing : Source.range) ->
          {start = premises.conclusion.stop; stop = closing.stop; replacement = ""}) premises.closing) in
      let chain = match lemma.proof.node with
        | Using (facts, _) -> {start = facts.stop; stop = facts.stop; replacement = " " ^ citation}
        | Method _ | Block _ | Incomplete _ ->
            {start = lemma.proof.range.start; stop = lemma.proof.range.start; replacement = "using " ^ citation ^ " "} in
      Some ([insert; remove] @ unbracket @ [chain])
  | Some _ | None -> None

(* The labels a lemma's proof gives the facts of [have], [obtain] and
   [assume] steps, and the further clauses of their statements, as
   [and b: Q] or [if h: A], and never uses: each name written once in the
   whole lemma, where it is given. Each comes with the range that removing it
   deletes, from the label to its statement, and whether it labels an
   [assume] clause, which the comparison of fixed theories reads with an
   empty name. *)
let unused_labels reading (lemma : Theory_syntax.lemma) =
  let counts = Hashtbl.create 64 in
  List.iter (fun (token : Lexer.token) ->
      let word = Lexer.spelling token in
      Hashtbl.replace counts word (1 + Option.value ~default:0 (Hashtbl.find_opt counts word)))
    (tokens_in reading (Source.range lemma.statement.source lemma.statement.start lemma.proof.range.stop));
  let found = ref [] in
  let label from name (statement : Source.range) assumed =
    if name <> "" && Hashtbl.find_opt counts name = Some 1 then
      match List.rev (tokens_in reading (Source.range statement.source from statement.start)) with
      | colon :: (written : Lexer.token) :: _ when Lexer.spelling colon = ":" && Lexer.spelling written = name ->
          found := (written, Source.range statement.source written.range.start statement.start, assumed) :: !found
      | _ -> () in
  (* The further clauses of a step's statement, as [and b: Q] or [if h: A],
     with their labels. *)
  let clauses ?(assumed = false) (statement : Source.range) =
    match Proof_statement.parse statement with
    | Error _ -> ()
    | Ok claim ->
        List.iter (fun (name, (clause : Source.range)) ->
            if clause.start > statement.start then label statement.start name clause assumed)
          (claim.conclusions @ claim.assumptions) in
  let rec proof (body : Proof_text.t) = match body.node with
    | Method _ -> ()
    | Using (_, nested) -> proof nested
    | Block steps | Incomplete (steps, _) -> List.iter step steps
  and step (item : Proof_text.step) = command item item.node
  and[@warning "-4"] command item = function
    | Have (name, statement, nested) -> label item.range.start name statement false; clauses statement; proof nested
    | Obtain (_, name, statement, nested) -> label item.range.start name statement false; clauses statement; proof nested
    | Assume (name, statement) -> label item.range.start name statement true; clauses ~assumed:true statement
    | Show (_, nested) | Consider (_, nested) -> proof nested
    | Scope steps -> List.iter step steps
    | Chained node -> command item node
    | _ -> () in
  proof lemma.proof;
  List.rev !found

let command_rules : command_rule list = [
  {name = "locale clause alignment"; run = (fun[@warning "-4"] context ->
      match context.command.node with
      | Locale {context = range; _} -> locale_clause_alignment context.reading context.command range
      | _ -> [])};
  {name = "assumption clause layout"; run = (fun context ->
      Option.fold ~none:[] ~some:(statement_assumption_layout context.reading) (stated_clauses context.command.node))};
  {name = "fixed type grouping"; run = (fun context ->
      Option.fold ~none:[] ~some:(statement_fixed_groups context.reading) (stated_clauses context.command.node))};
  {name = "field separator layout"; run = (fun[@warning "-4"] context ->
      match context.command.node with
      | Declaration ((Structure | Codata), range) -> field_comma_layout range
      | _ -> [])};
  {name = "documentation exemption placement"; run = (fun context -> pragma_placement ~reading:context.reading context.tokens context.command.pragmas)};
  {name = "import separation"; run = (fun context ->
      match context.header_import with
      | Some last when Option.fold ~none:true ~some:is_import context.previous && not (is_import context.command) ->
          let source = last.Source.source in
          let before = (Source.position source last.stop).line in
          let after = (Source.position source (Theory_syntax.extent context.command).start).line in
          let rec blank_between line =
            line < after && (blank (Source.line source line) || blank_between (line + 1)) in
          if blank_between (before + 1) then []
          else begin
            let start = (Theory_syntax.extent context.command).start in
            propose context.reading (if after = before then
                break_before ~blank:true source start (indent_of (Source.line source before))
              else Some [blank_before source after]);
            [context.command.range, "the first declaration is not separated from the imports by a blank line"]
          end
      | _ -> [])};
  {name = "theorem conclusion bindings"; run = (fun[@warning "-4"] context ->
      match context.command.node with
      | Lemma lemma -> conclusion_bindings lemma.statement
      | _ -> [])};
  {name = "premise in the conclusion"; run = (fun[@warning "-4"] context ->
      match context.command.node with
      | Lemma lemma ->
          (match premises_in context.reading lemma with
           | Some premises ->
               propose context.reading (premise_edits context.reading lemma premises);
               [premises.shows.range, "a premise is stated in the conclusion; state it as an assumption"]
           | None -> [])
      | _ -> [])};
  {name = "unused fact label"; run = (fun[@warning "-4"] context ->
      match context.command.node with
      | Lemma lemma ->
          List.map (fun ((written : Lexer.token), (removed : Source.range), _) ->
              propose context.reading (Some [{start = removed.start; stop = removed.stop; replacement = ""}]);
              written.range, "the label " ^ Lexer.spelling written ^ " is never used; leave the fact unnamed")
            (unused_labels context.reading lemma)
      | _ -> [])};
  {name = "positional assumption citation"; run = (fun[@warning "-4"] context ->
      match context.command.node with
      | Lemma lemma ->
          List.map (fun ((site : Source.range), citation) ->
              propose context.reading (Option.map (fun text ->
                  [{start = site.start; stop = site.stop; replacement = text}]) citation);
              site, "an assumption is cited by its position, as " ^ Source.slice site
                    ^ "; cite it by its label or its statement") (positional_citations context.reading lemma)
      | _ -> [])};
  {name = "scope indentation"; run = (fun[@warning "-4"] context ->
      let command = context.command in
      let actual = indent_of (Source.line command.range.source (Source.position command.range.source command.range.start).line) in
      match context.scope_indent, command.node with
      | Some base, Theory_syntax.Scope Command.End when actual <> base || not (first_on_line command.range.source command.range.start) ->
          propose context.reading (place command.range base);
          [command.range, "end is not aligned with its scope"]
      | Some _, Theory_syntax.Scope Command.End -> []
      | Some base, _ when actual <> base + 2 ->
          propose context.reading (shift_range (Theory_syntax.extent command) (base + 2 - actual));
          [command.range, "a declaration is not indented two spaces inside its scope"]
      | _ -> [])};
  {name = "bundle indentation"; run = (fun[@warning "-4"] context ->
      match context.command.node with
      | Bundle {declarations; _} -> bundle_indentation context.reading context.command.range declarations
      | _ -> [])};
  {name = "declaration separation"; run = (fun context ->
      declaration_separation context.reading context.previous context.command)};
  {name = "documentation format"; run = (fun context -> command_documentation_checks ~reading:context.reading context.command)};
  {name = "declaration documentation"; run = (fun[@warning "-4"] context ->
      let command = context.command in
      let declares = match command.node with
        | Declaration (Attributes, _) | Declaration (Include, _) | Scope _ | Import _ | Context _ | Notepad _ | Heading _ -> false
        | _ -> true in
      if declares && not context.exempt && Option.is_none command.documentation then
        [command.range, "the declaration is missing documentation"] else [])};
]

let command_rule_names = List.map (fun (rule : command_rule) -> rule.name) command_rules

(* Document-wide checks cover imports that do not emit command nodes. *)
type document_rule = { name : string; run : reading -> Theory_syntax.t -> (Source.range * string) list }

(* A directory's umbrella is the theory named after it, [D.D]. A theory at
   the workspace root has no directory name to match: from its text alone the
   checker cannot tell the root's umbrella from a standalone root theory, so
   neither umbrella rule judges a root-level theory: it is no [directory_owner],
   and its imports are not checked for ownership. The library wiring audit
   (tests/library_wiring.ml), which sees the whole workspace, checks the
   library root's umbrella and the theories beside it. *)
let directory_owner name =
  match List.rev (Theory_name.components name) with
  | leaf :: parent :: _ -> leaf = parent
  | _ -> false

let root_level name = match Theory_name.components name with [_] -> true | _ -> false

let document_rules : document_rule list = [
  {name = "public import ownership"; run = (fun _ document ->
      let owner = directory_owner document.name in
      if root_level document.name then []
      else List.filter_map (fun (import : Theory_syntax.import) ->
          if import.public && not owner then Some (import.site, "a public import occurs outside a directory umbrella")
          else if not import.public && owner then Some (import.site, "a directory umbrella has a private import")
          else None) document.imports)};
  {name = "directory umbrella contents"; run = (fun _ document ->
      if not (directory_owner document.name) then []
      else List.filter_map (fun (command : Theory_syntax.command) ->
          if is_import command then None
          else Some (command.range, "a directory umbrella contains a non-import command")) document.commands)};
  {name = "prelude imports"; run = (fun[@warning "-4"] reading document ->
      if Namespace.in_prelude document.name then []
      else List.filter_map (fun (import : Theory_syntax.import) ->
          let aliased = List.exists (fun (command : Theory_syntax.command) ->
              match command.node with
              | Import {path; alias = Some _; _} -> Ident.to_string path = Theory_name.to_string import.path
              | _ -> false) document.commands in
          if Namespace.in_prelude import.path && not aliased then begin
            (* The prelude supplies it: an import alone on its line goes. *)
            let source = reading.source in
            let line = line_of source import.site.start in
            let name = Theory_name.to_string import.path in
            if List.mem (trimmed (Source.line source line))
                (List.concat_map (fun prefix -> [prefix ^ name; prefix ^ name ^ " public"]) ["import "; "open import "])
            then propose reading (Some [delete_line source line]);
            Some (import.site, "a prelude theory is imported without an alias")
          end
          else None) document.imports)};
]

let document_rule_names = List.map (fun (rule : document_rule) -> rule.name) document_rules

(* Step rules share the structured-proof walk; their findings are located in
   the original source. Add a rule here without changing traversal. *)
type proof_step_context = { reading : reading; source : Source.t; base : int; indentation : Source.range -> int }
type proof_step_rule = { name : string; run : proof_step_context -> Proof_text.step -> (Source.range * string) list }

let proof_step_rules : proof_step_rule list = [
  {name = "step indentation"; run = (fun[@warning "-4"] context item ->
      let indentation = context.indentation item.Proof_text.range in
      match item.node with
      | Proof_text.Default | Fix _ | Assume _ -> []
      | Apply _ ->
          let explicit = match Lexer.scan item.range |> Array.to_list with
            | token :: _ -> Lexer.name_text token.kind = Some "apply"
            | [] -> false in
          if explicit && indentation <> context.base + 2 then begin
            propose context.reading (shift_range item.range (context.base + 2 - indentation));
            [item.range, "a proof step is not indented two spaces inside its proof"]
          end
          else []
      | Next when indentation <> context.base ->
          propose context.reading (shift_range item.range (context.base - indentation));
          [item.range, "next is not aligned with its proof"]
      | Next -> []
      | _ when indentation <> context.base + 2 ->
          propose context.reading (shift_range item.range (context.base + 2 - indentation));
          [item.range, "a proof step is not indented two spaces inside its proof"]
      | _ -> [])};
  {name = "scope closing indentation"; run = (fun[@warning "-4"] context item ->
      match item.Proof_text.node with
      | Scope _ ->
          let finish = Source.position context.source item.range.stop in
          let closing = Source.line context.source finish.line in
          if starts "}" (trimmed closing) && indent_of closing <> context.indentation item.range then
            let offset = Source.offset context.source {line = finish.line; character = 0} in
            propose context.reading (reindent context.source finish.line (context.indentation item.range));
            [Source.range context.source offset offset, "a closing brace is not aligned with its scope"]
          else []
      | _ -> [])};
]

let proof_step_rule_names = List.map (fun (rule : proof_step_rule) -> rule.name) proof_step_rules

(* Proof-level rules use the same walk as step rules, including nested proofs. *)
(* [claim] is the conclusion of the claim a proof proves, when it states one
   alone ({!sole_conclusion}). *)
type proof_context = { reading : reading; base : int; indentation : Source.range -> int; claim : Source.range option }
type proof_rule = { name : string; run : proof_context -> Proof_text.t -> (Source.range * string) list }

(* Whether a [show] states the thesis: [?thesis], or the claim's own
   conclusion written again. *)
let shows_thesis reading claim (statement : Source.range) =
  trimmed (Source.slice statement) = "?thesis"
  || Option.fold ~none:false ~some:(fun claim -> spellings reading claim = spellings reading statement) claim

(* A block that only shows its thesis, perhaps from facts: its [show] step
   and the [from] facts. *)
let[@warning "-4"] lone_show reading claim (proof : Proof_text.t) =
  match proof.node with
  | Block [{node = Show (statement, nested); range}] when shows_thesis reading claim statement ->
      Some (None, range, nested)
  | Block [{node = From facts; _}; {node = Show (statement, nested); range}] when shows_thesis reading claim statement ->
      Some (Some facts, range, nested)
  | _ -> None

(* The text that replaces a block that only shows its thesis: the [show]
   step's justification, a method or [using] facts and a method, with the
   [from] facts used first; or, without [from] facts, a structured proof,
   moved out as far as the [show] step was indented inside the block. *)
let[@warning "-4"] block_replacement (reading : reading) (proof : Proof_text.t) (facts, (step : Source.range), (nested : Proof_text.t)) =
  let source = reading.source in
  let method_text (justification : Proof_text.t) =
    let text = trimmed (Source.slice justification.range) in
    if starts "by" text then text else "by " ^ text in
  (* The facts used, then the method on the next line at the same column,
     as a [using] clause and its justification are laid out. *)
  let justified used (finish : Proof_text.t) = match used with
    | [] -> Some (method_text finish)
    | _ ->
        let separator =
          if first_on_line source proof.range.start then "\n" ^ String.make (column source proof.range.start) ' '
          else " " in
        Some ("using " ^ String.concat " " used ^ separator ^ method_text finish) in
  let from = Option.to_list (Option.map (fun facts -> trimmed (Source.slice facts)) facts) in
  match nested.node with
  | Method _ -> justified from nested
  | Using (listed, ({node = Method _; _} as finish)) -> justified (from @ [trimmed (Source.slice listed)]) finish
  | Block _ when facts = None && first_on_line source proof.range.start && first_on_line source step.start ->
      let shift = column source step.start - column source proof.range.start in
      let lines = String.split_on_char '\n' (Source.slice nested.range) in
      let moved = List.mapi (fun index line ->
          if index = 0 || blank line then Some (if index = 0 then line else "")
          else if indent_of line >= shift then Some (String.sub line shift (String.length line - shift))
          else None) lines in
      if shift < 0 || List.exists Option.is_none moved then None
      else Some (String.concat "\n" (List.map Option.get moved))
  | _ -> None

(* Whether a method's text is one group a second method may follow: a bare
   name, or a single parenthesised combination. *)
let one_group text =
  let length = String.length text in
  if length = 0 then false
  else if text.[0] <> '(' then String.for_all (fun c -> c <> ' ' && c <> '(' && c <> '\n') text
  else
    let rec scan depth index =
      if index = length then false
      else
        let depth = match text.[index] with '(' -> depth + 1 | ')' -> depth - 1 | _ -> depth in
        if depth = 0 then index = length - 1 else scan depth (index + 1) in
    scan 0 0

(* A proof by an initial method whose every case only shows its goal by one
   and the same method, as [proof (induct n) case Zero show ?case by simp
   next case (Suc n) then show ?case by simp qed]: the initial method and
   that method, as written. *)
let[@warning "-4"] uniform_cases (reading : reading) (proof : Proof_text.t) =
  match proof.node with
  | Block ({node = Apply initial; _} :: (_ :: _ :: _ as rest)) ->
      let rec branches current = function
        | [] -> [List.rev current]
        | ({node = Next; _} : Proof_text.step) :: more -> List.rev current :: branches [] more
        | step :: more -> branches (step :: current) more in
      let shown goal = List.mem (trimmed (Source.slice goal)) ["?case"; "?thesis"] in
      let finishing : Proof_text.step list -> Proof_script.t option = function
        | [{node = Case _; _}; {node = Then_facts; _}; {node = Show (goal, {node = Method finish; _}); _}]
        | [{node = Case _; _}; {node = Show (goal, {node = Method finish; _}); _}]
        | [{node = Case _; _}; {node = Chained (Show (goal, {node = Method finish; _})); _}] when shown goal ->
            Some finish
        | _ -> None in
      let initial_text = trimmed (Source.slice initial.range) in
      (match List.map finishing (branches [] rest) with
       | Some (first : Proof_script.t) :: _ :: _ as finishes
         when List.for_all (fun finish -> Option.map (fun (finish : Proof_script.t) ->
             spellings reading finish.range) finish = Some (spellings reading first.range)) finishes
              && one_group (trimmed (Source.slice first.range)) ->
           Some ((if one_group initial_text && starts "(" initial_text then initial_text else "(" ^ initial_text ^ ")"),
                 initial, first)
       | _ -> None)
  | _ -> None

let proof_rules : proof_rule list = [
  {name = "redundant proof block"; run = (fun context proof ->
      match lone_show context.reading context.claim proof with
      | Some ((_, _, nested) as shown) ->
          let replacement = block_replacement context.reading proof shown in
          propose context.reading (Option.map (fun text ->
              [{start = proof.range.start; stop = proof.range.stop; replacement = text}]) replacement);
          (match[@warning "-4"] nested.node with
           | Method _ | Using (_, {node = Method _; _}) -> [proof.range, "a one-method proof is wrapped in a redundant proof block"]
           | _ -> [proof.range, "a proof block only shows its thesis by a nested proof"])
      | None -> [])};
  {name = "uniform cases"; run = (fun context proof ->
      match uniform_cases context.reading proof with
      | Some (initial, _, finish) ->
          propose context.reading (Some [{start = proof.range.start; stop = proof.range.stop;
                                          replacement = "by " ^ initial ^ " " ^ trimmed (Source.slice finish.range)}]);
          [proof.range, "every case is shown by the same method; follow the proof method with it"]
      | None -> [])};
  {name = "proof alignment"; run = (fun context proof ->
      match proof.Proof_text.node with
      | Block _ when context.indentation proof.range <> context.base ->
          let source = proof.range.source in
          if first_on_line source proof.range.start then
            propose context.reading (reindent source (line_of source proof.range.start) context.base);
          [proof.range, "proof is not aligned with its declaration or step"]
      | Block _ | Incomplete _ | Method _ | Using _ -> [])};
]

let proof_rule_names = List.map (fun (rule : proof_rule) -> rule.name) proof_rules

(* Tactic rules inspect each node while the script walk supplies whether an
   enclosing combination already provides the required parentheses. *)
type tactic_context = { reading : reading; grouped : bool; enclosed : bool }
type tactic_rule = { name : string; run : tactic_context -> Proof_script.t -> (Source.range * string) list }

let rec ends_in_auto (tactic : Proof_script.t) = match tactic.node with
  | Call (name, _) -> Ident.to_string name = "auto"
  | Then (_, right) -> ends_in_auto right
  | Or_else (left, right) -> ends_in_auto left || ends_in_auto right
  | Try child | Repeat child -> ends_in_auto child

(* Whether another method follows a parenthesised one, as in [by (ext) (simp)],
   where the parentheses keep the second from reading as an argument. *)
let followed reading (range : Source.range) =
  let source = range.source in
  match token_from reading range.stop with
  | Some next ->
      Lexer.spelling next = "(" ||
      (line_of source next.range.start = line_of source range.stop && Option.is_some (Lexer.name_text next.kind))
  | None -> false

let tactic_rules : tactic_rule list = [
  {name = "tactic parentheses"; run = (fun context tactic ->
      match tactic.Proof_script.node with
      | Call (_, arguments) when arguments <> [] && not context.grouped && not context.enclosed ->
          let range = tactic.range in
          propose context.reading (Some [{start = range.start; stop = range.start; replacement = "("};
                                         {start = range.stop; stop = range.stop; replacement = ")"}]);
          [tactic.range, "a tactic with arguments is not parenthesised"]
      | Call (_, []) when context.enclosed && not (followed context.reading tactic.range) ->
          (* The parentheses go; a space keeps the name apart from a word before it. *)
          let text = Source.text tactic.range.source in
          let rec forward i = if text.[i] = ' ' || text.[i] = '\n' then forward (i + 1) else i in
          let rec backward i = if text.[i - 1] = ' ' || text.[i - 1] = '\n' then backward (i - 1) else i in
          let opening = forward tactic.range.start and closing = backward tactic.range.stop - 1 in
          let apart = opening > 0 && (match text.[opening - 1] with
              | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' | '\128' .. '\255' -> true
              | _ -> false) in
          propose context.reading (Some [{start = opening; stop = opening + 1; replacement = if apart then " " else ""};
                                         {start = closing; stop = closing + 1; replacement = ""}]);
          [tactic.range, "an argument-less tactic is parenthesised"]
      | Call _ | Then _ | Or_else _ | Try _ | Repeat _ -> [])};
  {name = "finishing auto"; run = (fun _ tactic ->
      match tactic.Proof_script.node with
      | Then (left, _) when ends_in_auto left -> [left.range, "auto is followed by another tactic"]
      | Call _ | Then _ | Or_else _ | Try _ | Repeat _ -> [])};
]

let tactic_rule_names = List.map (fun (rule : tactic_rule) -> rule.name) tactic_rules

(* Parsed command boundaries keep documentation and proof checks out of quoted
   mathematics and comments. The CLI checks member documentation against the
   actual checked declaration contexts separately. *)
let structural (reading : reading) =
  let source = reading.source in
  let line range = (Source.position source range.Source.start).line + 1 in
  (* A step is indented as its line is, unless it follows the brace that
     opens its scope on that line, as in [{ assume p], where it stands at
     its own column. *)
  let indentation (range : Source.range) =
    let text = Source.line source (line range - 1) in
    let column = column source range.start in
    let before = String.trim (String.sub text 0 (min column (String.length text))) in
    if before = "{" then column
    else indent_of text in
  let findings = ref [] in
  let report range message = findings := (line range, message) :: !findings in
  let code = Array.of_list reading.code in
  (* Continuations have no fixed column: require them to be further inside
     their containing statement or step. Clause headers have their own exact
     alignment rule. *)
  let continuation ?(clauses = false) ?(headers = false) base range =
    let first = (Source.position source range.Source.start).line in
    let last = (Source.position source range.stop).line in
    let lines = List.filter (fun n ->
        let text = code.(n) in
        not (blank text) && not (comment text) &&
        not (clauses && first_word text = "and") &&
        not (headers && List.mem (first_word text) ["where"; "satisfying"]))
        (List.init (max 0 (min last (Array.length code - 1) - first)) (fun i -> first + 1 + i)) in
    let outside = List.filter (fun n -> indent_of code.(n) <= base) lines in
    if outside <> [] then begin
      (* The continuation moves whole, keeping its own layout. *)
      let least = List.fold_left (fun least n -> min least (indent_of code.(n))) max_int lines in
      let delta = base + 2 - least in
      propose reading (List.fold_left (fun edits n -> Option.bind edits (fun edits ->
          Option.map (( @ ) edits) (reindent source n (indent_of (Source.line source n) + delta))))
          (Some []) lines);
      List.iter (fun n ->
          findings := (n + 1, "a continuation is not indented inside its containing statement") :: !findings) outside
    end in
  (* The proof-statement parser distinguishes separate clauses from
     mathematical conjunctions and supplies their actual source ranges. *)
  let separate_clauses ~message clauses =
    let rec compare = function
      | (_, first) :: ((_, second) :: _ as rest) ->
          if shared_clause_line first second then begin
            propose reading (Option.bind (separator reading first second) (fun (token : Lexer.token) ->
                break_clause reading token.range.start ["assume"; "if"; "where"]));
            report second message
          end;
          compare rest
      | _ -> () in
    compare clauses in
  let rec parameter_layout = function
    | (_, Some first) :: ((_, Some second) :: _ as rest) ->
        if first.Source.start <> second.Source.start then begin
          if (Source.position source first.stop).line = (Source.position source second.start).line then begin
            propose reading (Option.bind (separator reading first second) (fun (token : Lexer.token) ->
                break_clause reading token.range.start ["fix"; "obtain"; "for"]));
            report second "local fixed groups share a clause line"
          end;
          if token_spellings first = token_spellings second then begin
            (* The groups merge: [x :: A and y :: A] is [x y :: A]. *)
            let last = Option.bind (token_before reading first.start) (fun (colon : Lexer.token) ->
                if Lexer.spelling colon = ":" then token_before reading colon.range.start else None) in
            propose reading (match last, separator reading first second with
              | Some last, Some separator ->
                  Option.map (fun (name : Lexer.token) ->
                      [{start = last.range.stop; stop = name.range.start; replacement = " "}])
                    (token_from reading separator.range.stop)
              | _ -> None);
            report second "consecutive local fixed groups have the same type"
          end
        end;
        parameter_layout rest
    | _ :: rest -> parameter_layout rest
    | [] -> () in
  let parameter_group_lines ~keyword ~stop range =
    let rec seek = function
      | [] -> []
      | (token : Lexer.token) :: rest when Lexer.spelling token = keyword -> scan [] None rest
      | _ :: rest -> seek rest
    and scan brackets previous = function
      | [] -> []
      | (token : Lexer.token) :: rest ->
          let word = Lexer.spelling token in
          if brackets = [] && List.mem word stop then []
          else begin
            let issue = match word, brackets, previous with
              | "and", [], Some prior
                  when (Source.position source prior.Source.stop).line =
                       (Source.position source token.range.start).line ->
                  [token.range]
              | _ -> [] in
            let brackets = match Keywords.bracket brackets word with
              | Opens closing -> closing :: brackets
              | Closes -> (match brackets with _ :: tail -> tail | [] -> [])
              | Plain -> brackets in
            issue @ scan brackets (Some token.range) rest
          end in
    List.iter (fun (range : Source.range) ->
        propose reading (break_clause reading range.start [keyword]);
        report range "local fixed groups share a clause line")
      (seek (Lexer.scan range |> Array.to_list)) in
  (* The tokens of a range outside brackets. *)
  let top_level_tokens range =
    let rec scan brackets = function
      | [] -> []
      | (token : Lexer.token) :: rest ->
          let word = Lexer.spelling token in
          let inside = brackets <> [] in
          let brackets = match Keywords.bracket brackets word with
            | Opens closing -> closing :: brackets
            | Closes -> (match brackets with _ :: tail -> tail | [] -> [])
            | Plain -> brackets in
          (if inside || (brackets <> [] && Keywords.bracket [] word <> Plain) then [] else [token]) @ scan brackets rest in
    scan [] (tokens_in reading range) in
  (* Each [and] of a local clause group that begins its line is right-aligned
     with the group's head, as [if], [for], [where] or [obtain] is written,
     and the lines of its clause, up to the next [and] or [stop], that are
     indented past the [and] move with it; a continuation written at the
     step's own indentation stays where it is. *)
  let align_group (head : Lexer.token) (ands : Lexer.token list) stop =
    let expected = column source head.range.start + String.length (Lexer.spelling head) - 3 in
    let rec go = function
      | [] -> ()
      | (token : Lexer.token) :: rest ->
          if first_on_line source token.range.start && column source token.range.start <> expected then begin
            let first = line_of source token.range.start in
            let until = match rest with (next : Lexer.token) :: _ -> next.range.start | [] -> stop in
            let last = match token_before reading until with
              | Some (previous : Lexer.token) when previous.range.stop > token.range.start ->
                  line_of source previous.range.start
              | Some _ | None -> first in
            let current = column source token.range.start in
            let rec continuation line =
              if line > last then Some []
              else
                let text = Source.line source line in
                if blank text || indent_of text <= current then continuation (line + 1)
                else Option.bind (reindent source line (indent_of text + expected - current)) (fun edits ->
                    Option.map (( @ ) edits) (continuation (line + 1))) in
            propose reading (Option.bind (shift source first first (expected - current)) (fun edits ->
                Option.map (( @ ) edits) (continuation (first + 1))));
            findings := (first + 1, "a local clause is not right-aligned") :: !findings
          end;
          go rest in
    go ands in
  (* The groups a local claim heads with [if] and [for], each to the next
     head or the claim's end. *)
  let claim_groups (statement : Source.range) =
    let tokens = top_level_tokens statement in
    let heads = List.filter (fun (token : Lexer.token) -> List.mem (Lexer.spelling token) ["if"; "for"]) tokens in
    List.iteri (fun index (head : Lexer.token) ->
        let stop = match List.nth_opt heads (index + 1) with
          | Some (next : Lexer.token) -> next.range.start | None -> statement.stop in
        align_group head (List.filter (fun (token : Lexer.token) ->
            Lexer.spelling token = "and" && token.range.start > head.range.start && token.range.start < stop) tokens) stop)
      heads in
  let local_claim_layout statement =
    match Proof_statement.parse statement with
    | Error _ -> ()  (* The proof checker reports an invalid local statement. *)
    | Ok claim ->
        separate_clauses ~message:"local assumptions share a clause line" claim.assumptions;
        parameter_layout claim.parameters;
        if claim.assumptions <> [] || claim.parameters <> [] then claim_groups statement;
        let last = match List.rev claim.assumptions with
          | (_, range) :: _ -> Some range
          | [] -> (match List.rev claim.conclusions with (_, range) :: _ -> Some range | [] -> None) in
        (match last with
         | Some range when range.stop < statement.stop ->
             parameter_group_lines ~keyword:"for" ~stop:[]
               (Source.range source range.stop statement.stop)
         | _ -> ()) in
  let local_conclusion_lines ~message name statement =
    match Proof_statement.parse ~name statement with
    | Error _ -> ()
    | Ok claim -> separate_clauses ~message claim.conclusions in
  let rec script ~grouped (tactic : Proof_script.t) =
    let text = trimmed (Source.slice tactic.range) in
    let enclosed = starts "(" text && String.ends_with ~suffix:")" text in
    let context = {reading; grouped; enclosed} in
    List.iter (fun (rule : tactic_rule) ->
        List.iter (fun (range, message) -> report range message) (rule.run context tactic)) tactic_rules;
    match tactic.node with
    | Call _ -> ()
    | Then (left, right) ->
        script ~grouped:(grouped || enclosed) left;
        script ~grouped:(grouped || enclosed) right
    | Or_else (left, right) ->
        script ~grouped:(grouped || enclosed) left;
        script ~grouped:(grouped || enclosed) right
    | Try child | Repeat child -> script ~grouped:(grouped || enclosed) child in
  let rec proof ~local ?claim base (body : Proof_text.t) =
    let context = {reading; base; indentation; claim} in
    List.iter (fun (rule : proof_rule) ->
        List.iter (fun (range, message) -> report range message) (rule.run context body)) proof_rules;
    match body.node with
    | Using (facts, nested) ->
        if local && indentation body.range <> base + 2 then begin
          propose reading (place body.range (base + 2));
          report body.range "a using clause is not indented two spaces beyond its step"
        end;
        continuation (indentation body.range) (Source.range source body.range.start facts.stop);
        proof ~local ?claim base nested
    | Method tactic ->
        script ~grouped:false tactic;
        continuation (indentation body.range) (Source.range source body.range.start tactic.range.stop);
        if local && indentation body.range <> base + 2 then begin
          propose reading (place body.range (base + 2));
          report body.range "a justification is not indented two spaces beyond its step"
        end
    | Incomplete (_, diagnostic) -> report diagnostic.primary ("cannot parse proof: " ^ diagnostic.message)
    | Block steps ->
        let closing = Lexer.scan body.range |> Array.fold_left (fun found (token : Lexer.token) ->
            if token.kind = Name "qed" then Some token.range else found) None in
        (match closing with
         | None -> ()
         | Some qed ->
             if indentation qed <> base then begin
               if first_on_line source qed.start then propose reading (reindent source (line qed - 1) base);
               report qed "qed is not aligned with its proof"
             end;
             (match Option.bind (List.nth_opt steps 0) applied_tactic with
              | Some tactic
                  when tactic.range.start < qed.start &&
                    (Source.position source tactic.range.start).line > (Source.position source body.range.start).line ->
                  continuation base (Source.range source body.range.start tactic.range.stop)
              | _ -> ());
             (match Option.bind (List.nth_opt (List.rev steps) 0) applied_tactic with
              | Some tactic when tactic.range.start >= qed.stop ->
                  continuation base (Source.range source qed.start tactic.range.stop)
              | _ -> ()));
        steps_at base steps
  and steps_at base steps =
    let[@warning "-4"] group_kind (item : Proof_text.step) = match item.node with
      | Fix _ -> Some "fix" | Assume _ -> Some "assume" | _ -> None in
    let rec consume group = function
      | item :: rest when group_kind item <> None -> consume (item :: group) rest
      | rest -> List.rev group, rest in
    let check_group group =
      let seen_fix = ref false and seen_assume = ref false and previous = ref None in
      List.iter (fun (item : Proof_text.step) ->
          let word = Option.get (group_kind item) in
          let seen = if word = "fix" then seen_fix else seen_assume in
          if !seen then begin
            (* A repeat of the step just before joins it with [and]. *)
            if !previous = Some word then
              propose reading (Option.bind (token_from reading item.range.start) (fun (keyword : Lexer.token) ->
                  if keyword.range.start = item.range.start && Lexer.spelling keyword = word
                  then Some [{start = keyword.range.start; stop = keyword.range.stop; replacement = "and"}] else None));
            report item.range ("repeat " ^ word ^ " in a local parameter or assumption group; use and")
          end
          else seen := true;
          previous := Some word) group;
      let widest = List.fold_left (fun n item -> max n (String.length (Option.get (group_kind item)))) 3 group in
      List.iter (fun (item : Proof_text.step) ->
          ((match item.node with
           | Assume (name, statement) ->
               local_conclusion_lines ~message:"local assumptions share a clause line" name statement
           | Fix parameters ->
               let first = (Source.position source item.range.start).line in
               let last = (Source.position source item.range.stop).line in
               for n = first to min last (Array.length code - 1) do
                 let text = trimmed code.(n) in
                 let word = first_word text in
                 let rest = String.sub text (String.length word) (String.length text - String.length word) in
                 match top_level rest "and" with
                 | Some at when List.mem word ["fix"; "and"] ->
                     let offset = line_start source n + indent_of code.(n) + String.length word + at + 1 in
                     propose reading (break_clause reading offset ["fix"]);
                     findings := (n + 1, "local fixed groups share a clause line") :: !findings
                 | Some _ | None -> ()
               done;
               parameter_layout parameters
           | _ -> ()) [@warning "-4"]);
          let name = Option.get (group_kind item) in
          continuation ~clauses:true (indentation item.range) item.range;
          let expected = base + 2 + widest - String.length name in
          if indentation item.range <> expected then begin
            propose reading (shift_range item.range (expected - indentation item.range));
            report item.range "a local fix or assumption is not right-aligned"
          end;
          let first = line item.range in
          Source.slice item.range |> String.split_on_char '\n' |> List.iteri (fun offset text ->
              if offset > 0 && first_word text = "and" && indent_of text <> base + 2 + widest - 3 then begin
                propose reading (reindent source (first - 1 + offset) (base + 2 + widest - 3));
                findings := (first + offset, "a local clause is not right-aligned") :: !findings
              end)) group in
    let rec walk = function
      | [] -> ()
      | item :: rest when group_kind item <> None ->
          let group, remaining = consume [item] rest in check_group group; walk remaining
      | item :: rest -> step base item; walk rest in
    walk steps
  and step base (item : Proof_text.step) =
    let claim ?conclusion (statement : Source.range) (nested : Proof_text.t) =
      continuation (indentation item.range) (Source.range source item.range.start statement.Source.stop);
      local_claim_layout statement;
      (match nested.node with
       | Method _ | Using _ when (Source.position source statement.stop).line = (Source.position source nested.range.start).line ->
           propose reading (break_before source nested.range.start (indentation item.range + 2));
           report nested.range "a step and its justification share a line"
       | Block _ | Incomplete _ | Method _ | Using _ -> ());
      proof ~local:true ?claim:conclusion (indentation item.range) nested in
    let[@warning "-4"] rec visit node = match node with
      | Proof_text.Have (_, statement, nested) | Show (statement, nested) ->
          claim ?conclusion:(sole_conclusion statement) statement nested
      | Consider (statement, nested) -> claim statement nested
      | Obtain (parameters, name, statement, nested) ->
          parameter_layout parameters;
          let header = Source.range source item.range.start statement.start in
          parameter_group_lines ~keyword:"obtain" ~stop:["where"] header;
          local_conclusion_lines ~message:"local obtained facts share a clause line" name statement;
          (* The parameters are a group [obtain] heads, the facts one [where] heads. *)
          let header_tokens = top_level_tokens header in
          let find word = List.find_opt (fun (token : Lexer.token) -> Lexer.spelling token = word) header_tokens in
          (match find "obtain", find "where" with
           | Some obtain, Some where_ ->
               align_group obtain (List.filter (fun (token : Lexer.token) ->
                   Lexer.spelling token = "and" && token.range.start > obtain.range.start
                   && token.range.start < where_.range.start) header_tokens) where_.range.start;
               (match Proof_statement.parse ~name statement with
                | Ok claim ->
                    let rec separators = function
                      | (_, first) :: ((_, second) :: _ as rest) ->
                          Option.to_list (separator reading first second) @ separators rest
                      | _ -> [] in
                    let facts_stop = match claim.assumptions, claim.parameters with
                      | [], [] -> statement.stop
                      | _ -> (match List.find_opt (fun (token : Lexer.token) -> List.mem (Lexer.spelling token) ["if"; "for"])
                                      (top_level_tokens statement) with
                             | Some (head : Lexer.token) -> head.range.start | None -> statement.stop) in
                    align_group where_ (separators claim.conclusions) facts_stop
                | Error _ -> ())
           | _ -> ());
          claim statement nested
      | Scope steps ->
          steps_at (indentation item.range) steps
      | Bundle {declarations; _} ->
          List.iter (fun (range, message) -> report range message)
            (bundle_indentation reading item.range declarations);
          List.iter (fun range -> continuation (indentation range) range) declarations
      | Chained nested -> visit nested
      | Presume (_, statement) | Define (_, statement) | Let (_, statement)
      | Declare statement | Note (_, statement) | From statement | With statement ->
          continuation (indentation item.range) (Source.range source item.range.start statement.stop)
      | Case _ -> continuation (indentation item.range) item.range
      | _ -> ()
    in
    let context = {reading; source; base; indentation} in
    List.iter (fun (rule : proof_step_rule) ->
        List.iter (fun (range, message) -> report range message) (rule.run context item)) proof_step_rules;
    Option.iter (fun (tactic : Proof_script.t) ->
        script ~grouped:false tactic;
        continuation (indentation item.range) (Source.range source item.range.start tactic.range.stop))
      (applied_tactic item);
    visit item.node in
  match reading.parsed with
  | Error (diagnostic, more) ->
      List.iter (fun (d : Diagnostic.t) -> report d.primary ("cannot parse theory: " ^ d.message)) (diagnostic :: more);
      List.rev !findings
  | Ok document ->
      (* A theory that parses has lexed. *)
      let tokens = match reading.lexed with Some (tokens, _) -> tokens | None -> [||] in
      List.iter (fun (rule : document_rule) ->
          List.iter (fun (range, message) -> report range message) (rule.run reading document)) document_rules;
      if Option.is_none document.documentation && Pragma.allows Missing_documentation document.pragmas = None then
        findings := (1, "the theory is missing documentation") :: !findings;
      List.iter (fun (range, message) -> report range message) (pragma_placement ~reading tokens document.pragmas);
      (match document.documentation with
       | None -> ()
       | Some block ->
           (match Array.find_opt (fun (token : Lexer.token) -> token.kind = Name "theory") tokens with
            | None -> ()
            | Some header -> List.iter (fun (range, message) -> report range message)
                (documentation_checks ~reading header.range block)));
      let scopes = ref [] in
      let scope_indents = ref [] in
      let previous = ref None in
      let header_import = match List.rev document.imports with
        | (last : Theory_syntax.import) :: _ -> Some last.site | [] -> None in
      List.iter (fun (command : Theory_syntax.command) ->
          let scope_indent = match !scope_indents with base :: _ -> Some base | [] -> None in
          let own = Pragma.allows Missing_documentation command.pragmas <> None in
          let covered = own || List.exists Fun.id !scopes in
          let context = {reading; command; tokens; previous = !previous; header_import; scope_indent; exempt = covered} in
          List.iter (fun (rule : command_rule) ->
              List.iter (fun (range, message) -> report range message) (rule.run context)) command_rules;
          if closes_scope command then begin
            (match !scope_indents with _ :: rest -> scope_indents := rest | [] -> ());
            (match !scopes with _ :: rest -> scopes := rest | [] -> ())
          end;
          (* A form with no continuation lines is passed over. *)
          ((match command.node with
           | Lemma lemma ->
               continuation (indentation command.range)
                 (Source.range source command.range.start lemma.statement.start);
               continuation (indentation command.range) lemma.statement
           | Declaration ((Definition | Function | Notation | Data | Codata | Structure | Class |
                           Inductive | Coinductive | Type | Alias | Pattern), range) ->
               continuation ~headers:true (indentation command.range) range
           | Specification {declaration; _} | Quotient {declaration; _} | Corecursive_function {declaration; _}
           | Recursive_function {declaration; _} ->
               continuation ~headers:true (indentation command.range) declaration
           | Bundle {declarations; _} ->
               List.iter (fun range -> continuation (indentation range) range) declarations
           | Locale _ | Context _ | Scope (Command.Namespace _ | Include_scope _) ->
               continuation ~headers:true (indentation command.range) command.range
           | Method _ | Macro _ | Lemmas _ ->
               continuation (indentation command.range) command.range
           | Interpretation interpretation ->
               let prefix = Source.range source command.range.start interpretation.proof.range.start in
               let tokens = Lexer.scan prefix in
               if Array.length tokens > 0 then
                 continuation (indentation command.range)
                   (Source.range source command.range.start tokens.(Array.length tokens - 1).range.stop)
           | Instance instance ->
               let base = indentation command.range in
               continuation ~headers:true base instance.declaration;
               let previous_definition = ref None in
               List.iter (fun (definition : Theory_syntax.command) ->
                   List.iter (fun (range, message) -> report range message)
                     (declaration_separation reading !previous_definition definition);
                   List.iter (fun (range, message) -> report range message) (command_documentation_checks ~reading definition);
                   List.iter (fun (range, message) -> report range message) (pragma_placement ~reading tokens definition.pragmas);
                   if indentation definition.range <> base + 2 then begin
                     propose reading (shift_range (Theory_syntax.extent definition) (base + 2 - indentation definition.range));
                     report definition.range "an instance definition is not indented two spaces inside its instance"
                   end;
                   continuation (base + 2) definition.range;
                   previous_definition := Some definition) instance.definitions
           | _ -> ()) [@warning "-4"]);
          let claim = match[@warning "-4"] command.node with
            | Lemma lemma -> lemma_conclusion lemma.statement
            | _ -> None in
          List.iter (proof ~local:false ?claim (indentation command.range)) (Theory_syntax.proofs command);
          if opens_scope command then begin
            scopes := covered :: !scopes;
            scope_indents := indentation command.range :: !scope_indents
          end;
          previous := Some command) document.commands;
      List.rev !findings

let check_file text =
  let reading = read text in
  List.sort_uniq compare (run_lines ~legacy:false reading @ structural reading)

(* Measures past which a proof is usually clearer split, named or restated,
   each reported once where it is exceeded. They are advice: a long line or
   a long fact list may be the clearest way to write a step. *)
let advice_limits = [
  "line", 120; "using", 8; "method facts", 10; "script", 4; "OF nesting", 3; "proof lines", 150; "nesting", 6]

let limit name = List.assoc name advice_limits

let advice text =
  let reading = read text in
  let source = reading.source in
  let found = ref [] in
  let say offset message = found := (line_of source offset + 1, message) :: !found in
  (* Characters, not bytes, of each line. *)
  List.iteri (fun index line ->
      let characters = String.fold_left (fun count c -> if Char.code c land 0xC0 = 0x80 then count else count + 1) 0 line in
      if characters > limit "line" then
        found := (index + 1, Printf.sprintf "the line is %d characters long; break it at a natural point" characters) :: !found)
    reading.raw;
  let rec of_depth (fact : Fact_expression.t) =
    List.fold_left (fun deepest -> function
        | Fact_expression.With facts -> max deepest (1 + List.fold_left (fun d fact -> max d (of_depth fact)) 0 facts)
        | Simplified facts -> max deepest (List.fold_left (fun d fact -> max d (of_depth fact)) 0 facts)
        | Of _ | Where _ | Case_names _ | Symmetric -> deepest) 0 fact.transformations in
  let facts (range : Source.range) = match Fact_expression.parse range with Ok facts -> facts | Error _ -> [] in
  let nested_of (fact : Fact_expression.t) =
    if of_depth fact >= limit "OF nesting" then
      say fact.range.start "[OF] transformations nest three deep; name the intermediate facts" in
  let cite offset range =
    let cited = facts range in
    List.iter nested_of cited;
    if List.length cited > limit "using" then
      say offset (Printf.sprintf "the step cites %d facts; group them or prove an intermediate fact" (List.length cited)) in
  let rec leaves (script : Proof_script.t) = match script.node with
    | Call _ -> 1
    | Then (left, right) | Or_else (left, right) -> leaves left + leaves right
    | Try child | Repeat child -> leaves child in
  let rec calls (script : Proof_script.t) = match script.node with
    | Call (_, arguments) ->
        let cited = List.concat_map (function
            | Proof_script.Fact fact -> [fact]
            | Modifier modifier -> fst modifier.facts :: snd modifier.facts
            | Name _ | Term _ | Bare_term _ -> []) arguments in
        List.iter nested_of cited;
        if List.length cited > limit "method facts" then
          say script.range.start (Printf.sprintf "the method is given %d facts; group them in a named collection or prove a lemma" (List.length cited))
    | Then (left, right) | Or_else (left, right) -> calls left; calls right
    | Try child | Repeat child -> calls child in
  let script (tactic : Proof_script.t) =
    calls tactic;
    if leaves tactic >= limit "script" then
      say tactic.range.start (Printf.sprintf "the method script combines %d methods; give the proof structure" (leaves tactic)) in
  (* Depth counts the structured blocks and scopes around a step, not a
     terminal [by]; a proof is reported once, where it first goes deep. *)
  let deep = ref false in
  let enter depth offset =
    if depth >= limit "nesting" && not !deep then begin
      deep := true;
      say offset "proofs nest six deep here; move the inner argument into a lemma"
    end in
  let rec proof depth (body : Proof_text.t) =
    match body.node with
    | Method tactic -> script tactic
    | Using (cited, nested) -> cite body.range.start cited; proof depth nested
    | Block steps | Incomplete (steps, _) ->
        enter (depth + 1) body.range.start;
        List.iter (step (depth + 1)) steps
  and step depth (item : Proof_text.step) = match item.node with
    | Have (_, _, nested) | Show (_, nested) | Obtain (_, _, _, nested) | Consider (_, nested) -> proof depth nested
    | Scope steps -> enter (depth + 1) item.range.start; List.iter (step (depth + 1)) steps
    | Apply tactic -> script tactic
    | Chained command -> step depth {item with node = command}
    | From range | With range | Note (_, range) -> cite item.range.start range
    | Fix _ | Assume _ | Presume _ | Default | Declare _ | Bundle _ | Then_facts | Define _ | Let _ | Next | Case _
    | Also _ | Moreover _ -> () in
  (match reading.parsed with
   | Error _ -> ()
   | Ok document ->
       List.iter (fun (command : Theory_syntax.command) ->
           List.iter (fun (body : Proof_text.t) ->
               let lines = line_of source body.range.stop - line_of source body.range.start + 1 in
               if lines > limit "proof lines" then
                 say body.range.start (Printf.sprintf "the proof is %d lines long; split it into lemmas" lines);
               deep := false;
               proof 0 body) (Theory_syntax.proofs command)) document.commands);
  List.sort_uniq compare !found

(* Member documentation and witness layout, in the actual syntax context
   before each declaration: the checked prefix is the authority for names
   and notation. *)
let check_checked (checked : Theory_document.checked) =
  let failures = ref [] and current = ref checked.initial and scopes = ref [] in
  let tokens = lazy (Lexer.scan_theory (Source.whole checked.document.source)) in
  let record range message =
    let line = (Source.position range.Source.source range.start).line + 1 in
    failures := (line, message) :: !failures in
  List.iter2 (fun (command : Theory_syntax.command) (result : Theory_document.result) ->
      if closes_scope command then (match !scopes with _ :: rest -> scopes := rest | [] -> ());
      let covered = Pragma.allows Missing_documentation command.pragmas <> None || List.exists Fun.id !scopes in
      (match[@warning "-4"] command.node with
       | Lemma lemma when Array.exists (fun (token : Lexer.token) ->
             token.kind = Lexer.Name "obtains") (Lexer.scan lemma.statement) ->
           let cases = ref [] in
           let fixed = match Theory.target !current with
             | None -> [] | Some (_, locale) -> Locale.parameters locale in
           (match Parser.parse_lemma_range (Theory.syntax !current) ~scope:(Theory.scope !current) ~fixed
              ~on_obtains:(fun found -> cases := found) lemma.statement with
            | Error diagnostic -> record diagnostic.primary ("cannot inspect witness layout: " ^ diagnostic.message)
            | Ok _ -> List.iter (fun (range, message) -> record range message) (obtained_layout !cases))
       | Declaration ((Data | Codata | Structure | Class), range) ->
           let members = ref [] in
           (match Parser.parse_command_range (Theory.syntax !current) ~scope:(Theory.scope !current)
              ~on_members:(fun found -> members := found) range with
            | Error diagnostic -> record diagnostic.primary ("cannot inspect declaration members: " ^ diagnostic.message)
            | Ok _ -> List.iter (fun (member : Parser.member) ->
                Option.iter (fun block -> List.iter (fun (range, message) -> record range message)
                    (documentation_checks member.range block)) member.documentation;
                List.iter (fun (range, message) -> record range message)
                  (pragma_placement (Lazy.force tokens) member.pragmas);
                if not covered && Option.is_none member.documentation &&
                   Option.is_none (Pragma.allows Missing_documentation member.pragmas) then
                  record member.range ("the member " ^ Source.slice member.range ^ " is missing documentation")) !members)
       | Instance instance ->
           List.iter (fun (definition : Theory_syntax.command) ->
               if not covered && Option.is_none definition.documentation &&
                  Option.is_none (Pragma.allows Missing_documentation definition.pragmas) then
                 record definition.range "the instance definition is missing documentation") instance.definitions
       | _ -> ());
      if opens_scope command then scopes := covered :: !scopes;
      current := result.theory) checked.document.commands checked.results;
  List.sort_uniq compare !failures

(* Repairs never reach into a token or comment. An edit of whitespace may
   not replace a byte of either, nor insert strictly inside one; an edit
   that rewrites tokens replaces whole tokens and no comment. Within a
   round the groups are taken in the order proposed; a group that meets an
   accepted edit waits for the next round, which reads the text afresh. *)
let whitespace value = String.for_all (fun c -> c = ' ' || c = '\t' || c = '\n' || c = '\r') value

let layout text edit =
  whitespace (String.sub text edit.start (edit.stop - edit.start)) && whitespace edit.replacement

let choose (reading : reading) groups =
  let text = Source.text reading.source in
  let length = String.length text in
  let occupied = Bytes.make (length + 1) '\000' and interior = Bytes.make (length + 1) '\000'
  and commented = Bytes.make (length + 1) '\000' and documented = Bytes.make (length + 1) '\000' in
  let mark (range : Source.range) =
    for i = range.start to range.stop - 1 do Bytes.set occupied i '\001' done;
    for i = range.start + 1 to range.stop - 1 do Bytes.set interior i '\001' done in
  Option.iter (fun (tokens, comments) ->
      Array.iter (fun (token : Lexer.token) ->
          mark token.range;
          if Lexer.is_documentation token.kind then
            for i = token.range.start + 1 to token.range.stop - 1 do Bytes.set documented i '\001' done) tokens;
      List.iter (fun (range : Source.range) ->
          mark range; for i = range.start to range.stop - 1 do Bytes.set commented i '\001' done) comments)
    reading.lexed;
  let rec none bytes i stop = i >= stop || (Bytes.get bytes i = '\000' && none bytes (i + 1) stop) in
  (* An edit within one documentation comment rewrites its prose. *)
  let rec all bytes i stop = i >= stop || (Bytes.get bytes i = '\001' && all bytes (i + 1) stop) in
  let valid edit =
    edit.start >= 0 && edit.start <= edit.stop && edit.stop <= length
    && (Bytes.get documented edit.start = '\001' && all documented edit.start edit.stop
        || Bytes.get interior edit.start = '\000'
           && (if layout text edit then none occupied edit.start edit.stop
               else Bytes.get interior edit.stop = '\000' && none commented edit.start edit.stop)) in
  let meets a b = a.start <= b.stop && b.start <= a.stop in
  List.fold_left (fun accepted group ->
      if List.for_all valid group && not (List.exists (fun edit -> List.exists (meets edit) accepted) group)
      then group @ accepted else accepted) [] groups

let apply text edits =
  let edits = List.sort (fun a b -> Int.compare a.start b.start) edits in
  let buffer = Buffer.create (String.length text + 64) in
  let cursor = List.fold_left (fun cursor edit ->
      Buffer.add_substring buffer text cursor (edit.start - cursor);
      Buffer.add_string buffer edit.replacement;
      edit.stop) 0 edits in
  Buffer.add_substring buffer text cursor (String.length text - cursor);
  Buffer.contents buffer

(* The words of a range, with each of [holes], ranges within it, replaced by
   the words given for it. *)
let words reading (range : Source.range) holes =
  let holes = List.sort (fun ((a : Source.range), _) ((b : Source.range), _) -> Int.compare a.start b.start) holes in
  (* Documentation is read as it is respelt the British way. *)
  let spellings reading range = List.map (fun (token : Lexer.token) ->
      if Lexer.is_documentation token.kind
      then Option.value ~default:(Lexer.spelling token) (Hashtbl.find_opt (respellings reading) token.range.start)
      else Lexer.spelling token)
      (tokens_in reading range) in
  let rec go start = function
    | [] -> spellings reading (Source.range range.source start range.stop)
    | ((hole : Source.range), filling) :: rest ->
        spellings reading (Source.range range.source start hole.start) @ filling @ go hole.stop rest in
  go range.start holes

(* What a repair must keep: the parsed theory, read without its layout and
   with each sanctioned rewrite read as what it rewrites. A method is its
   call tree, whatever parentheses enclose it; a block that only shows the
   thesis, as [?thesis] or as the claim's conclusion written again, is its
   justification, with any [from] facts used first, and facts used twice in
   a row are one list; a proof whose cases each show their goal by one
   method is its initial method followed by that one; a heading is its title, quoted or
   not; the imports are a set, without those of prelude theories that bind
   no alias, which the prelude supplies. *)
let shape (reading : reading) (document : Theory_syntax.t) =
  let spell = spellings reading in
  let rec script (tactic : Proof_script.t) = match tactic.node with
    | Call (name, arguments) ->
        ["call"; Ident.to_string name] @ List.concat_map (fun (argument : Proof_script.argument) ->
            match argument with
            | Name (name, _) -> [Ident.to_string name]
            | Fact fact -> spell fact.range
            | Term range | Bare_term range -> spell range
            | Modifier modifier -> spell modifier.range) arguments @ ["end"]
    | Then (left, right) -> ["then"] @ script left @ script right
    | Or_else (left, right) -> ["or"] @ script left @ script right
    | Try child -> ["try"] @ script child
    | Repeat child -> ["repeat"] @ script child in
  (* Facts used twice in a row are one list. *)
  let used facts = function "using" :: rest -> ("using" :: facts) @ rest | words -> ("using" :: facts) @ words in
  let[@warning "-4"] rec proof ?claim (body : Proof_text.t) = match lone_show reading claim body, body.node with
    | Some (None, _, nested), _ -> proof nested
    | Some (Some facts, _, nested), _ -> used (spell facts) (proof nested)
    | None, Block _ when Option.is_some (uniform_cases reading body) ->
        let _, initial, finish = Option.get (uniform_cases reading body) in
        ("by" :: "then" :: script initial) @ script finish
    | None, Method tactic -> "by" :: script tactic
    | None, Using (facts, nested) -> used (spell facts) (proof ?claim nested)
    | None, Block steps -> "proof" :: sequence steps @ ["qed"]
    | None, Incomplete _ -> "incomplete" :: spell body.range
  (* Consecutive [fix] steps are one list of parameters, each with its type,
     and consecutive [assume] steps one list of named clauses. *)
  and[@warning "-4"] sequence = function
    | [] -> []
    | ({node = Fix _; _} : Proof_text.step) :: _ as items ->
        let rec take = function
          | ({node = Fix list; _} : Proof_text.step) :: rest ->
              let more, rest = take rest in list @ more, rest
          | rest -> [], rest in
        let fixed, rest = take items in
        ("fix" :: parameters fixed) @ sequence rest
    | ({node = Assume _; _} : Proof_text.step) :: _ as items ->
        let rec take = function
          | ({node = Assume (name, statement); _} : Proof_text.step) :: rest ->
              let clauses = match Proof_statement.parse ~name statement with
                | Ok claim -> List.concat_map (fun (name, range) -> name :: ":" :: spell range @ [";"]) claim.conclusions
                | Error _ -> name :: spell statement in
              let more, rest = take rest in clauses @ more, rest
          | rest -> [], rest in
        let clauses, rest = take items in
        ("assume" :: clauses) @ sequence rest
    | item :: rest -> step item @ sequence rest
  and parameters list = List.concat_map (fun (name, kind) -> name :: Option.fold ~none:[] ~some:spell kind @ [";"]) list
  and step (item : Proof_text.step) = words reading item.range (holes item.range item.node)
  and holes (range : Source.range) (node : Proof_text.command) = match[@warning "-4"] node with
    | Obtain (fixed, _, statement, nested) ->
        (* The parameters, between [obtain] and [where], are a typed list. *)
        let tokens = tokens_in reading (Source.range range.source range.start statement.start) in
        let rec after = function
          | (token : Lexer.token) :: rest when Lexer.spelling token = "obtain" -> rest
          | _ :: rest -> after rest
          | [] -> [] in
        let listed = match after tokens with
          | (first : Lexer.token) :: _ as rest ->
              (match List.find_opt (fun (token : Lexer.token) -> Lexer.spelling token = "where") rest with
               | Some (where_ : Lexer.token) when where_.range.start > first.range.start ->
                   [Source.range range.source first.range.start where_.range.start, parameters fixed]
               | _ -> [])
          | [] -> [] in
        listed @ [nested.range, proof nested]
    | Have (_, statement, nested) | Show (statement, nested) ->
        [nested.range, proof ?claim:(sole_conclusion statement) nested]
    | Consider (_, nested) -> [nested.range, proof nested]
    | Apply tactic -> [tactic.range, script tactic]
    | Scope ((first : Proof_text.step) :: _ as steps) ->
        let last : Proof_text.step = List.nth steps (List.length steps - 1) in
        [Source.range first.range.source first.range.start last.range.stop, sequence steps]
    | Chained node -> holes range node
    | _ -> [] in
  (* A [fixes] clause is its list of parameters, each with its type. *)
  let statement (range : Source.range) =
    match Array.to_list (Lexer.scan range) with
    | (first : Lexer.token) :: rest when Lexer.spelling first = "fixes" ->
        let groups, remaining = fixed_groups ["assumes"; "shows"; "obtains"] rest in
        ("fixes" :: List.concat_map (fun (_, group) ->
             let names, kind = fixed_names_and_type group in
             let kind = Option.fold ~none:[] ~some:(List.map Lexer.spelling) kind in
             List.concat_map (fun name -> Lexer.spelling name :: kind @ [";"]) names) groups)
        @ List.map Lexer.spelling remaining
    | tokens -> List.map Lexer.spelling tokens in
  let rec command (item : Theory_syntax.command) =
    match[@warning "-4"] item.node with
    | Heading (level, title) ->
        let title = String.trim title in
        let title = if String.length title >= 2 && title.[0] = '"' && title.[String.length title - 1] = '"'
          then String.sub title 1 (String.length title - 2) else title in
        ["heading"; (match level with Section -> "1" | Subsection -> "2" | Subsubsection -> "3"); title]
    | Instance instance ->
        words reading (Theory_syntax.extent item)
          (List.map (fun (body : Proof_text.t) -> body.range, proof body) (Theory_syntax.proofs item)
           @ List.map (fun (definition : Theory_syntax.command) -> Theory_syntax.extent definition, command definition)
               instance.definitions)
    | Lemma lemma ->
        let stated, proved = match premises_in reading lemma with
          | Some premises when Option.is_some (premise_edits reading lemma premises) ->
              (* Premises in the conclusion are read as the assumptions they
                 become, chained into the proof. *)
              let citation = citation_words (Option.get (premise_citation premises)) in
              statement (Source.range lemma.statement.source lemma.statement.start premises.shows.range.start)
              @ List.concat (List.mapi (fun index premise ->
                  (if index = 0 && premises.assumed = 0 then "assumes" else "and") :: spell premise) premises.stated)
              @ ("shows" :: spell premises.conclusion),
              (match lemma.proof.node with
               | Using (facts, nested) -> ("using" :: spell facts) @ citation @ proof nested
               | Method _ | Block _ | Incomplete _ -> ("using" :: citation) @ proof lemma.proof)
          | Some _ | None -> statement lemma.statement, proof ?claim:(lemma_conclusion lemma.statement) lemma.proof in
        (* An unused label, written once, is read as removed. *)
        let unlabelled found = List.fold_left (fun found ((written : Lexer.token), _, assumed) ->
            let name = Lexer.spelling written in
            let rec go = function
              | word :: ":" :: rest when word = name -> (if assumed then [""; ":"] else []) @ rest
              | word :: rest -> word :: go rest
              | [] -> [] in
            go found) found (unused_labels reading lemma) in
        unlabelled (cited lemma (words reading (Theory_syntax.extent item)
          [lemma.statement, stated; lemma.proof.range, proved]))
    | _ ->
        words reading (Theory_syntax.extent item)
          (Option.fold ~none:[] ~some:(fun range -> [range, statement range]) (stated_clauses item.node)
           @ List.map (fun (body : Proof_text.t) -> body.range, proof body) (Theory_syntax.proofs item))
  (* A lemma's proof with each positional citation of an assumption read as
     the citation that replaces it. *)
  and cited lemma found =
    let replacements = List.filter_map (fun ((site : Source.range), citation) ->
        Option.map (fun text -> spell site, citation_words text) citation) (positional_citations reading lemma) in
    let rec go = function
      | [] -> []
      | ("assms" :: "(" :: _ :: ")" :: rest as all) ->
          (match List.assoc_opt (List.filteri (fun index _ -> index < 4) all) replacements with
           | Some words -> words @ go rest
           | None -> List.hd all :: go (List.tl all))
      | word :: rest -> word :: go rest in
    if replacements = [] then found else go found in
  let supplied path alias = alias = None && Namespace.in_prelude path in
  let aliased path = List.exists (fun (command : Theory_syntax.command) -> match[@warning "-4"] command.node with
      | Import {path = other; alias = Some _; _} -> Ident.to_string other = Theory_name.to_string path
      | _ -> false) document.commands in
  let imports =
    List.filter_map (fun (import : Theory_syntax.import) ->
        if supplied import.path (if aliased import.path then Some "" else None) then None
        else Some (Theory_name.to_string import.path ^ if import.public then " public" else "")) document.imports
    @ List.filter_map (fun (command : Theory_syntax.command) -> match[@warning "-4"] command.node with
        | Import {path; alias; opened; public} ->
            if alias = None && Namespace.in_prelude (Theory_name.of_ident path) then None
            else Some (String.concat " " [Ident.to_string path; Option.value ~default:"" alias;
                                          string_of_bool opened; string_of_bool public])
        | _ -> None) document.commands in
  ( Theory_name.to_string document.name,
    List.sort String.compare imports,
    List.filter_map (fun (item : Theory_syntax.command) ->
        if is_import item then None else Some (command item)) document.commands )

let settle_limit = 64

let fix text =
  let groups = ref [] in
  let propose group = groups := group :: !groups in
  let original = read ~propose text in
  let expected = Result.map (shape original) original.parsed in
  let spelled (reading : reading) = Array.map Lexer.spelling (tokens_of reading) in
  let rec round count (reading : reading) =
    groups := [];
    ignore (run_lines ~legacy:false reading @ structural reading);
    let text = Source.text reading.source in
    match choose reading (List.rev !groups) with
    | [] -> Ok text
    | _ when count = settle_limit -> Error (Printf.sprintf "the repairs do not settle after %d rounds" settle_limit)
    | edits ->
        let fixed = read ~propose (apply text edits) in
        let laid_out = List.for_all (layout text) edits in
        (* Where the fixed theory first differs, for the refusal. *)
        let differs = match expected, fixed.parsed with
          | Ok (name, imports, commands), Ok document ->
              let name', imports', commands' = shape fixed document in
              if name <> name' || imports <> imports' then Some "its imports"
              else
                let rec first items expected found = match items, expected, found with
                  | (item : Theory_syntax.command) :: items, words :: expected, words' :: found ->
                      if words = words' then first items expected found
                      else Some (Printf.sprintf "the command at line %d" (line_of fixed.source item.range.start + 1))
                  | _, [], [] -> None
                  | _ -> Some "its commands" in
                first (List.filter (fun command -> not (is_import command)) document.commands) commands commands'
          | Ok _, Error _ -> Some "its parse"
          | Error _, _ -> if laid_out then None else Some "its tokens" in
        let differs = match differs with
          | None when laid_out && spelled fixed <> spelled reading -> Some "its tokens"
          | differs -> differs in
        match differs with
        | Some what -> Error ("a repair would change " ^ what ^ "; none is made")
        | None -> round (count + 1) fixed in
  round 0 original
