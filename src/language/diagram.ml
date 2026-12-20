[@@@warning "+4"]

(** Diagrams in documentation; see the interface. *)

type language = Mermaid | Tikz | Interactive

let language_name = function Mermaid -> "mermaid" | Tikz -> "tikz" | Interactive -> "interactive"

let of_info_string info =
  match Cmarkit.Block.Code_block.language_of_info_string info with
  | Some ("mermaid", caption) -> Some (Mermaid, String.trim caption)
  | Some ("tikz", caption) -> Some (Tikz, String.trim caption)
  | Some ("interactive", caption) -> Some (Interactive, String.trim caption)
  | _ -> None

let of_code_block block =
  Option.bind (Cmarkit.Block.Code_block.info_string block) (fun (info, _) ->
      Option.map (fun (language, caption) ->
          language, caption, String.concat "\n" (List.map fst (Cmarkit.Block.Code_block.code block)))
        (of_info_string info))

exception Malformed of string

let fail format = Printf.ksprintf (fun message -> raise (Malformed message)) format

let is_letter = function 'a'..'z' | 'A'..'Z' | '@' -> true | _ -> false

let blank character = character = ' ' || character = '\t' || character = '\n' || character = '\r'

(* A line up to its first [%] that no odd run of backslashes escapes. *)
let without_comment line =
  let length = String.length line in
  let rec find index backslashes =
    if index >= length then line
    else match line.[index] with
      | '%' when backslashes mod 2 = 0 -> String.sub line 0 index
      | '\\' -> find (index + 1) (backslashes + 1)
      | _ -> find (index + 1) 0 in
  find 0 0

(* Control sequences that read or write files, run code, load packages,
   build the name of another control sequence or change how TeX reads its
   input: none belongs in a picture. Nothing outside the picture's source
   enforces this: TeX Live's [openin_any] no longer restricts what TeX reads,
   and [-no-shell-escape] stops only commands. *)
let forbidden = ["openin"; "openout"; "read"; "readline"; "write"; "immediate"; "newwrite"; "newread"; "catcode";
                 "documentclass"; "usepackage"; "RequirePackage"; "special"; "directlua"; "latelua"; "csname";
                 "endcsname"; "endinput"; "scantokens"; "everyeof"; "shipout"; "makeatletter"; "makeatother";
                 "ExplSyntaxOn"; "ExplSyntaxOff"; "UseName"; "ExpandArgs"]

(* Whether a name belongs to the families that open files by name, such as
   [\input], [\InputIfFileExists], [\includegraphics], [\pgfimage],
   [\pgfplotxyfile], [\pdffiledump] and the [filecontents] environment. Each
   family is excluded whole, because its members differ by package. *)
let names_a_file name =
  let name = String.lowercase_ascii name in
  String.starts_with ~prefix:"pdf" name
  || List.exists (Text.contains name) ["input"; "include"; "file"; "image"; "graphic"]

let pictures = ["tikzpicture"; "tikzcd"]

(* TikZ's [plot file{name}] reads coordinates from a file; [file] is its
   only operand that takes a brace straight after the word. *)
let plot_file text =
  let is_word = function 'a'..'z' | 'A'..'Z' | '\\' -> true | _ -> false in
  List.iter (fun index ->
      let rec after position =
        if position < String.length text && blank text.[position] then after (position + 1) else position in
      let next = after (index + 4) in
      if (index = 0 || not (is_word text.[index - 1])) && next < String.length text && text.[next] = '{' then
        fail "TikZ's plot file is not allowed in a diagram: write the coordinates in the picture.")
    (Text.occurrences text "file")

let tikz text =
  let text = String.concat "\n" (List.map without_comment (String.split_on_char '\n' text)) in
  let length = String.length text in
  (* TeX reads [^^75] as the letter [u], so a name so spelt escapes the
     check of control sequences below. *)
  if Text.contains text "^^" then fail "^^ is not allowed in a diagram: write the character itself.";
  plot_file text;
  let braces = ref 0 and environments = ref [] and pictures_seen = ref 0 and library = ref false in
  let outside () = !environments = [] in
  (* The environment name after [\begin] or [\end], and where it ends. *)
  let environment_name command index =
    let index = ref index in
    while !index < length && blank text.[!index] do incr index done;
    if !index >= length || text.[!index] <> '{' then fail "\\%s must be followed by an environment name in braces." command;
    match String.index_from_opt text !index '}' with
    | None -> fail "\\%s{ is never closed." command
    | Some close -> String.trim (String.sub text (!index + 1) (close - !index - 1)), close + 1 in
  let rec scan index =
    if index < length then
      match text.[index] with
      | '\\' when index + 1 < length && is_letter text.[index + 1] ->
          let stop = ref (index + 1) in
          while !stop < length && is_letter text.[!stop] do incr stop done;
          let name = String.sub text (index + 1) (!stop - index - 1) in
          if List.mem name forbidden || names_a_file name || String.contains name '@' then
            fail "\\%s is not allowed in a diagram." name;
          (match name with
           | "begin" ->
               let environment, next = environment_name name !stop in
               if environment = "document" then fail "A tikz diagram is a picture, not a document: the site supplies the preamble.";
               if names_a_file environment then fail "The environment %s is not allowed in a diagram." environment;
               if outside () then begin
                 if !braces > 0 then fail "A picture cannot begin inside braces.";
                 if not (List.mem environment pictures) then
                   fail "A tikz diagram must be a tikzpicture or tikzcd environment, not %s." environment;
                 if !pictures_seen > 0 then fail "A tikz diagram is a single picture; write a second block for another.";
                 incr pictures_seen
               end;
               environments := environment :: !environments;
               scan next
           | "end" ->
               let environment, next = environment_name name !stop in
               (match !environments with
                | [] -> fail "\\end{%s} ends no environment." environment
                | open_ :: rest ->
                    if open_ <> environment then fail "\\end{%s} ends \\begin{%s}." environment open_;
                    environments := rest);
               scan next
           | "usetikzlibrary" when outside () ->
               if !pictures_seen > 0 then fail "\\usetikzlibrary must come before the picture.";
               library := true;
               scan !stop
           | _ ->
               if outside () && !braces = 0 then
                 fail "Only \\usetikzlibrary lines may precede the picture, not \\%s." name;
               scan !stop)
      | '\\' -> scan (index + 2)
      | '{' ->
          if outside () && !braces = 0 then
            if !library then library := false
            else fail "Only \\usetikzlibrary lines may precede the picture.";
          incr braces;
          scan (index + 1)
      | '}' ->
          if !braces = 0 then fail "A } closes no {.";
          decr braces;
          scan (index + 1)
      | character ->
          if outside () && !braces = 0 && not (blank character) then
            if !pictures_seen > 0 then fail "Nothing may follow the picture."
            else fail "Only \\usetikzlibrary lines may precede the picture.";
          scan (index + 1) in
  scan 0;
  if !braces > 0 then fail "A { is never closed.";
  (match !environments with open_ :: _ -> fail "\\begin{%s} is never ended." open_ | [] -> ());
  if !pictures_seen = 0 then fail "A tikz diagram must be a tikzpicture or tikzcd environment."

let kinds = ["graph"; "flowchart"; "sequenceDiagram"; "classDiagram"; "classDiagram-v2"; "stateDiagram";
             "stateDiagram-v2"; "erDiagram"; "journey"; "gantt"; "pie"; "quadrantChart"; "requirementDiagram";
             "gitGraph"; "mindmap"; "timeline"; "sankey-beta"; "xychart-beta"; "block-beta"]

let directions = ["TB"; "TD"; "BT"; "RL"; "LR"]

(* Node shapes nest brackets; text in double quotes is a label. An
   asymmetric node, [id>label], opens with [>] straight after its name. *)
let brackets body =
  let length = String.length body in
  let closing = function '(' -> ')' | '[' -> ']' | '{' -> '}' | _ -> ']' in
  let rec scan index stack quoted =
    if index >= length then (
      if quoted then fail "A quoted label is never closed.";
      match stack with
      | opening :: _ -> fail "A %c is never closed." opening
      | [] -> ())
    else
      let character = body.[index] in
      if quoted then scan (index + 1) stack (character <> '"')
      else match character with
        | '"' -> scan (index + 1) stack true
        | '(' | '[' | '{' -> scan (index + 1) (character :: stack) false
        | '>' when index > 0 && (match body.[index - 1] with 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> true | _ -> false) ->
            scan (index + 1) ('>' :: stack) false
        | ')' | ']' | '}' ->
            (match stack with
             | opening :: rest when closing opening = character -> scan (index + 1) rest false
             | opening :: _ -> fail "A %c closes a %c." character opening
             | [] -> fail "A %c closes nothing." character)
        | _ -> scan (index + 1) stack false in
  scan 0 [] false

let mermaid text =
  let lines = String.split_on_char '\n' text |> List.map String.trim in
  (* Optional front matter between [---] lines, then comments and blanks. *)
  let lines = match lines with
    | "---" :: rest ->
        let rec skip = function
          | "---" :: rest -> rest
          | _ :: rest -> skip rest
          | [] -> fail "The diagram's front matter is never closed by ---." in
        skip rest
    | lines -> lines in
  let meaningful = List.filter (fun line ->
      line <> "" && not (String.length line >= 2 && String.sub line 0 2 = "%%")) lines in
  match meaningful with
  | [] -> fail "A mermaid diagram cannot be empty."
  | header :: body ->
      let words = String.split_on_char ' ' header |> List.filter (( <> ) "") in
      let kind = List.hd words in
      let kind = match String.index_opt kind ';' with Some index -> String.sub kind 0 index | None -> kind in
      if not (List.mem kind kinds) then
        fail "A mermaid diagram begins with its kind, such as graph, flowchart or sequenceDiagram, not %s." kind;
      if kind = "graph" || kind = "flowchart" then begin
        (match words with
         | _ :: direction :: _ ->
             let direction = match String.index_opt direction ';' with Some index -> String.sub direction 0 index | None -> direction in
             if not (List.mem direction directions) then
               fail "A %s's direction is one of TB, TD, BT, RL or LR, not %s." kind direction
         | _ -> ());
        if body = [] then fail "A mermaid %s needs at least one node or edge." kind;
        brackets (String.concat "\n" body)
      end
      else if body = [] && kind <> "pie" then fail "A mermaid %s needs content after its header." kind

let asset_path text =
  let path = String.trim text in
  let components = String.split_on_char '/' path in
  let character = function 'a'..'z' | 'A'..'Z' | '0'..'9' | '-' | '_' | '.' -> true | _ -> false in
  if not (String.starts_with ~prefix:"assets/diagrams/" path && String.ends_with ~suffix:".js" path)
     || not (List.for_all (fun part -> part <> "" && part.[0] <> '.'
                                      && String.for_all character part) components)
     || Filename.basename path = ".js" then
    Error "Write one relative .js path beneath assets/diagrams/, without URLs, whitespace or traversal."
  else Ok path

let preview_path path = Filename.remove_extension path ^ ".svg"

let validate language text =
  try
    (match language with Tikz -> tikz text | Mermaid -> mermaid text
     | Interactive -> (match asset_path text with Ok _ -> () | Error message -> fail "%s" message));
    Ok ()
  with Malformed message -> Error message
