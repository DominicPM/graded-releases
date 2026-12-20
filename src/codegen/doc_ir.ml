[@@@warning "+4"]

open Graded
module I = Cmarkit.Inline
module B = Cmarkit.Block

type inline = Text of string | Code of string | Emphasis of inline list | Strong of inline list
  | Link of inline list * string option
  | Reference of {label : inline list; target : Documentation.entity option; automatic : bool}
  | Math of string | Break
type block = Paragraph of inline list | Heading of int * inline list
  | Listing of {language : string; text : string}
  | Diagram of {language : string; caption : string; text : string}
  | List of block list list | Quote of block list | Preserved of string
type t = {blocks : block list; original : string; source : Source.range}
type rendering = {body : string; companion : string; notices : string list}
type destination = {name : string; uri : string option}
type linker = Documentation.entity -> destination option

let of_documentation documentation =
  let document = Documentation.parse documentation in
  let rec inline = function
    | I.Text (text, _) -> [Text text]
    | I.Code_span (code, _) -> [Code (I.Code_span.code code)]
    | I.Inlines (items, _) -> List.concat_map inline items
    | I.Emphasis (item, _) -> [Emphasis (inline (I.Emphasis.inline item))]
    | I.Strong_emphasis (item, _) -> [Strong (inline (I.Emphasis.inline item))]
    | I.Break _ -> [Break]
    | I.Ext_math_span (math, _) -> [Math (I.Math_span.tex math)]
    | I.Link (link, _) ->
        let label = inline (I.Link.text link) in
        (match Documentation.link_reference link with
         | Some reference ->
             let[@warning "-4"] automatic = match label with [Code name] -> String.equal name reference.written | _ -> false in
             [Reference {label; target = reference.target; automatic}]
         | None ->
             let destination = match I.Link.reference_definition (Cmarkit.Doc.defs document) link with
               | Some (Cmarkit.Link_definition.Def (definition, _)) -> Option.map fst (Cmarkit.Link_definition.dest definition)
               | _ -> None in
             [Link (label, destination)])
    | other ->
        let paragraph = B.Paragraph (B.Paragraph.make other, Cmarkit.Meta.none) in
        [Text (String.trim (Cmarkit_commonmark.of_doc (Cmarkit.Doc.make ~defs:(Cmarkit.Doc.defs document) paragraph)))] in
  let rec block = function
    | B.Blocks (items, _) -> List.concat_map block items
    | B.Blank_line _ | B.Link_reference_definition _ -> []
    | B.Paragraph (paragraph, _) -> [Paragraph (inline (B.Paragraph.inline paragraph))]
    | B.Heading (heading, _) -> [Heading (B.Heading.level heading, inline (B.Heading.inline heading))]
    | B.List (items, _) -> [List (List.map (fun (item, _) -> block (B.List_item.block item)) (B.List'.items items))]
    | B.Block_quote (quote, _) -> [Quote (block (B.Block_quote.block quote))]
    | B.Code_block (code, _) ->
        (match Graded.Diagram.of_code_block code with
         | Some (language, caption, text) -> [Diagram {language = Graded.Diagram.language_name language; caption; text}]
         | None ->
             let language = match B.Code_block.info_string code with
               | Some (info, _) -> (match B.Code_block.language_of_info_string info with Some (language, _) -> language | None -> "")
               | None -> "" in
             [Listing {language; text = String.concat "\n" (List.map fst (B.Code_block.code code))}])
    | B.Ext_math_block (code, _) -> [Paragraph [Math (String.concat "\n" (List.map fst (B.Code_block.code code)))]]
    | other -> [Preserved (Cmarkit_commonmark.of_doc (Cmarkit.Doc.make ~defs:(Cmarkit.Doc.defs document) other))] in
  {blocks = block (Cmarkit.Doc.block document); original = Documentation.text (Documentation.source documentation);
   source = Documentation.span (Documentation.source documentation)}

let replace predicate text =
  let buffer = Buffer.create (String.length text) in
  String.iter (fun character -> Buffer.add_string buffer (predicate character)) text;
  Buffer.contents buffer
let md_text = replace (function ('[' | ']' | '*' | '_' | '`' | '\\' as c) -> "\\" ^ String.make 1 c | c -> String.make 1 c)
let odoc_text = replace (function ('[' | ']' | '{' | '}' | '@' | '\\' as c) -> "\\" ^ String.make 1 c | c -> String.make 1 c)
let safe_url url = not (I.Link.is_unsafe url) && not (String.exists (fun c -> c = '\n' || c = '\r' || c = '(' || c = ')' || c = '{' || c = '}') url)

let markdown ~target_language ~linker document =
  let notices = ref [] in
  let code text =
    let longest = ref 0 and run = ref 0 in
    String.iter (fun c -> if c = '`' then (incr run; longest := max !longest !run) else run := 0) text;
    let fence = String.make (!longest + 1) '`' in
    (* CommonMark strips one space from each end of a padded span; pad only
       where a backtick or such a space would otherwise be misread. *)
    let padded = text <> "" && (text.[0] = '`' || text.[String.length text - 1] = '`' ||
      (text.[0] = ' ' && text.[String.length text - 1] = ' ' && String.exists (( <> ) ' ') text)) in
    if padded then fence ^ " " ^ text ^ " " ^ fence else fence ^ text ^ fence in
  let rec inlines items = String.concat "" (List.map inline items)
  and inline = function
    | Text text -> md_text text | Code text -> code text | Break -> "\n"
    | Emphasis items -> "*" ^ inlines items ^ "*" | Strong items -> "**" ^ inlines items ^ "**"
    | Math text -> code text
    | Link (items, url) -> link (inlines items) url
    | Reference {label; target; automatic} ->
        let destination = Option.bind target linker in
        let shown = match automatic, destination with true, Some destination -> code destination.name | _ -> inlines label in
        link shown (Option.bind destination (fun destination -> destination.uri))
  and link shown = function Some url when safe_url url -> "[" ^ shown ^ "](" ^ url ^ ")" | _ -> shown in
  let listing language text =
    let language = if String.equal language target_language then language else "text" in
    let rec fence count = let candidate = String.make count '`' in
      if String.split_on_char '\n' text |> List.exists (fun line -> String.starts_with ~prefix:candidate (String.trim line)) then fence (count + 1) else candidate in
    let fence = fence 3 in fence ^ language ^ "\n" ^ text ^ "\n" ^ fence in
  let rec blocks items = String.concat "\n\n" (List.map block items)
  and block = function
    | Paragraph items -> inlines items
    | Heading (level, items) -> String.make level '#' ^ " " ^ inlines items
    | Listing {language; text} -> listing language text
    | Diagram {language; caption; text} ->
        notices := "diagram retained as labelled source and in companion documentation" :: !notices;
        md_text caption ^ "\n\n" ^ listing language text
    | List items -> String.concat "\n" (List.map (fun item -> "- " ^ String.concat "\n  " (String.split_on_char '\n' (blocks item))) items)
    | Quote items -> String.concat "\n" (List.map (fun line -> "> " ^ line) (String.split_on_char '\n' (blocks items)))
    | Preserved text ->
        notices := "unsupported documentation retained as text and in companion documentation" :: !notices;
        listing "text" text in
  let body = blocks document.blocks in
  {body; companion = document.original; notices = List.sort_uniq String.compare !notices}

(* Odoc source as blocks of words, so a printer can fill paragraphs to its
   margin. A word never contains a space outside a code span or markup atom. *)
type odoc_block = Words of string list | Verbatim of string list * string | Items of odoc_block list list

let balanced text =
  let depth = ref 0 in
  String.iter (function '[' -> incr depth | ']' -> decr depth; if !depth < 0 then depth := min_int / 2 | _ -> ()) text;
  !depth = 0
let odoc_code text =
  if balanced text && not (String.contains text '\\') then text
  else replace (function ('[' | ']' | '\\' as c) -> "\\" ^ String.make 1 c | c -> String.make 1 c) text

let odoc_blocks ~linker document =
  let notices = ref [] in
  let rec fragments items = List.concat_map fragment items
  and fragment = function
    | Text text -> [`Split (odoc_text text)] | Code text -> [`Atom ("[" ^ odoc_code text ^ "]")] | Break -> [`Split " "]
    | Emphasis items -> markup "{i" items | Strong items -> markup "{b" items
    | Math text -> [`Atom ("{m " ^ odoc_text text ^ "}")]
    | Link (items, url) -> link (fragments items) url
    | Reference {label; target; automatic} ->
        let destination = Option.bind target linker in
        let shown = match automatic, destination with
          | true, Some destination -> [`Atom ("[" ^ odoc_code destination.name ^ "]")]
          | _ -> fragments label in
        link shown (Option.bind destination (fun destination -> destination.uri))
  and markup opening items = `Atom opening :: `Split " " :: fragments items @ [`Atom "}"]
  and link shown = function Some url when safe_url url -> `Atom ("{{:" ^ url ^ "}") :: shown @ [`Atom "}"] | _ -> shown in
  let words fragments =
    let words = ref [] and current = Buffer.create 32 in
    let flush () = if Buffer.length current > 0 then begin words := Buffer.contents current :: !words; Buffer.clear current end in
    List.iter (function
        | `Atom text -> Buffer.add_string current text
        | `Split text -> String.iter (function ' ' | '\n' | '\t' | '\r' -> flush () | c -> Buffer.add_char current c) text)
      fragments;
    flush (); List.rev !words in
  let rec blocks items = List.concat_map block items
  and block = function
    | Paragraph items -> [Words (words (fragments items))]
    | Heading (level, items) -> [Words (words (`Atom ("{" ^ string_of_int (min 5 level)) :: `Split " " :: fragments items @ [`Atom "}"]))]
    | Listing {language; text} ->
        [Verbatim (words [`Split (odoc_text (if String.equal language "" then "Source example" else language ^ " example") ^ ":")],
                   replace (fun c -> if c = '}' then "\\}" else String.make 1 c) text)]
    | Diagram {language; caption; text} ->
        notices := "diagram retained as labelled source and in companion documentation" :: !notices;
        Words (words [`Split (odoc_text caption)]) :: block (Listing {language; text})
    | List items -> [Items (List.map blocks items)]
    | Quote items -> blocks items
    | Preserved text ->
        notices := "unsupported documentation retained as text and in companion documentation" :: !notices;
        block (Listing {language = "text"; text}) in
  let result = blocks document.blocks in
  result, List.sort_uniq String.compare !notices

let rec odoc_source = function
  | Words words -> String.concat " " words
  | Verbatim (label, text) -> String.concat " " label ^ "\n{v\n" ^ text ^ "\nv}"
  | Items items -> String.concat "\n" (List.map (fun item -> "- " ^ String.concat "\n\n  " (List.map odoc_source item)) items)

let odoc ~linker document =
  let blocks, notices = odoc_blocks ~linker document in
  {body = String.concat "\n\n" (List.map odoc_source blocks); companion = document.original; notices}

let contains fragment text =
  let rec search position = position + String.length fragment <= String.length text &&
    (String.sub text position (String.length fragment) = fragment || search (position + 1)) in search 0
let hazardous body = contains "(*" body || contains "*)" body || String.contains body '"'

type ocaml_doc = Comment of Pretty.t | Attribute of string

let ocaml_doc ~linker document =
  let blocks, notices = odoc_blocks ~linker document in
  let source = String.concat "\n\n" (List.map odoc_source blocks) in
  let open Pretty in
  (* A code span too long for its line is filled at its own spaces, its
     lines continuing in the column after its bracket, as ocamlformat does. *)
  let word value = match String.index_opt value ' ' with
    | None -> text value
    | Some space -> match String.rindex_from_opt value space '[' with
      | None -> text value
      | Some opening ->
          let inside = String.sub value (opening + 1) (String.length value - opening - 1) in
          text (String.sub value 0 (opening + 1)) ^^
            align (fill (List.map text (List.filter (( <> ) "") (String.split_on_char ' ' inside)))) in
  let rec layout = function
    | Words words -> fill (List.map word words)
    | Verbatim (label, body) ->
        fill (List.map text label) ^^ hardline ^^ text "{v" ^^ hardline ^^ lines body ^^ hardline ^^ text "v}"
    | Items items -> separate hardline (List.map (fun item ->
        text "- " ^^ nest 2 (separate blank_line (List.map layout item))) items) in
  (if hazardous source then Attribute (Printf.sprintf "%S" source)
   (* The terminator moves to a line of its own rather than take a word with it. *)
   else Comment (text "(** " ^^ nest 4 (separate blank_line (List.map layout blocks)) ^^ group (space ^^ text "*)"))), notices

let with_sections document sections =
  let section (title, (body : t)) = Heading (2, [Text "Source constructor "; Code title]) :: body.blocks in
  match document, sections with
  | _, [] -> document
  | Some document, _ -> Some {document with blocks = document.blocks @ List.concat_map section sections}
  | None, (_, first) :: _ -> Some {first with blocks = List.concat_map section sections}

let rust_attachment rendering =
  let body = String.map (fun c -> if c = '\r' then '\n' else c) rendering.body in
  String.concat "\n" (List.map (fun line -> if line = "" then "///" else "/// " ^ line) (String.split_on_char '\n' body))
