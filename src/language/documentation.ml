[@@@warning "+4"]

(** Documentation comments; see the interface. *)

type kind = Theory | Constant | Type | Class | Fact | Notation | Bundle | Locale | Interpretation | Module | Method | Mapping
  | Derivation | Registration | Reflection | Rule_set

let kinds = [Theory, "theory"; Constant, "constant"; Type, "type"; Class, "class"; Fact, "fact";
             Notation, "notation"; Bundle, "bundle"; Locale, "locale"; Interpretation, "interpretation";
             Module, "module"; Method, "method"; Mapping, "mapping"; Derivation, "derivation"; Registration, "registration"; Reflection, "reflection";
             Rule_set, "ruleset"]

let kind_name kind = List.assoc kind kinds

let kind_of_name name = List.find_map (fun (kind, spelling) -> if spelling = name then Some kind else None) kinds

type entity = { kind : kind; name : Ident.t }

let theory_entity name = { kind = Theory; name = Theory_name.to_ident name }

let named_theory entity = if entity.kind = Theory then Some (Theory_name.of_ident entity.name) else None

(* Kinds in the order of their declaration, as [compare] orders them. *)
let kind_rank = function
  | Theory -> 0 | Constant -> 1 | Type -> 2 | Class -> 3 | Fact -> 4 | Notation -> 5 | Bundle -> 6 | Locale -> 7
  | Interpretation -> 8 | Module -> 9 | Method -> 10 | Mapping -> 11 | Derivation -> 12 | Registration -> 13
  | Reflection -> 14 | Rule_set -> 15

(* By kind, then by the name's spelling, comparing without writing either:
   entities key the documentation and keyword maps every import joins. *)
let compare_entity a b =
  match Int.compare (kind_rank a.kind) (kind_rank b.kind) with
  | 0 -> Ident.compare_spelling a.name b.name
  | order -> order

module Entities = Map.Make (struct type t = entity let compare = compare_entity end)

(* [lines.(i)] is the source extent of text line [i], which begins at text
   offset [starts.(i)]; a blank line is empty at the end of its marker's line. *)
type block = { span : Source.range; lines : Source.range array; starts : int array; text : string }

let block tokens =
  let payload (token : Lexer.token) = match Lexer.documentation_range token.kind with
    | Some range -> range
    | None -> invalid_arg "Documentation.block: not a documentation token" in
  let payloads = List.map payload tokens in
  let first, last = match tokens with
    | [] -> invalid_arg "Documentation.block: no documentation lines"
    | first :: _ -> first, List.nth tokens (List.length tokens - 1) in
  let source = first.range.source in
  let text = Source.text source in
  let conventional (range : Source.range) =
    if range.start < range.stop && text.[range.start] = ' ' then range.start + 1 else range.start in
  let indentation (range : Source.range) start =
    let cursor = ref start in
    while !cursor < range.stop && (text.[!cursor] = ' ' || text.[!cursor] = '\t') do incr cursor done;
    !cursor - start in
  let blank range start = start + indentation range start = range.stop in
  let common = List.fold_left (fun common (range : Source.range) ->
      let start = conventional range in
      if blank range start then common
      else
        let width = indentation range start in
        match common with
        | None -> Some (start, width)
        | Some (other, shared) ->
            let length = ref 0 in
            while !length < min width shared && text.[start + !length] = text.[other + !length] do incr length done;
            Some (start, !length)) None payloads in
  let shared = match common with None -> 0 | Some (_, shared) -> shared in
  let lines = List.map (fun (range : Source.range) ->
      let start = conventional range in
      if blank range start then Source.range source range.stop range.stop
      else Source.range source (start + shared) range.stop) payloads |> Array.of_list in
  let buffer = Buffer.create 256 in
  let starts = Array.mapi (fun index line ->
      if index > 0 then Buffer.add_char buffer '\n';
      let start = Buffer.length buffer in
      Buffer.add_string buffer (Source.slice line);
      start) lines in
  {span = Source.range source first.range.start last.range.stop; lines; starts; text = Buffer.contents buffer}

let markdown source =
  let text = Source.text source in
  let starts = ref [0] in
  String.iteri (fun index character -> if character = '\n' then starts := (index + 1) :: !starts) text;
  let starts = Array.of_list (List.rev !starts) in
  let lines = Array.mapi (fun index first ->
      let last = if index + 1 = Array.length starts then String.length text else starts.(index + 1) - 1 in
      Source.range source first last) starts in
  {span = Source.whole source; lines; starts; text}

let generated ~uri text =
  let lines = List.map (fun line -> if line = "" then "///" else "/// " ^ line) (String.split_on_char '\n' text) in
  let source = Source.make ~uri ~version:0 (String.concat "\n" lines) in
  Lexer.scan ~documentation:true (Source.whole source) |> Array.to_list
  |> List.filter (fun (token : Lexer.token) -> Lexer.is_documentation token.kind)
  |> block

let text block = block.text

let span block = block.span

let source_offset block offset =
  let rec find low high =
    if low >= high then max 0 (low - 1)
    else
      let middle = low + (high - low) / 2 in
      if block.starts.(middle) <= offset then find (middle + 1) high
      else find low middle in
  let line = find 0 (Array.length block.starts) in
  let range = block.lines.(line) in
  min range.stop (range.start + max 0 (offset - block.starts.(line)))

let source_range block first last =
  Source.range block.span.source (source_offset block first) (max (source_offset block first) (source_offset block last))

type reference = { label : Source.range; written : string; kind : kind option; target : entity option }

type tag = { set : string; key : string option; range : Source.range }

let tag_to_string tag = match tag.key with None -> tag.set | Some key -> tag.set ^ ":" ^ key

(* Each reference is keyed by the text offset of its label. *)
type t = { block : block; references : (int * reference) list; tags : tag list }

let reference_key = Cmarkit.Meta.key ()

let link_reference link =
  Option.bind (Cmarkit.Inline.Link.referenced_label link) (fun label ->
      Cmarkit.Meta.find reference_key (Cmarkit.Label.meta label))

(* A label that is exactly one code span, such as [`kind@name`], names a
   declaration; any other label is an ordinary CommonMark reference. *)
let written label =
  let text = Cmarkit.Label.text_to_string label in
  let length = String.length text in
  let fence = ref 0 in
  while !fence < length && text.[!fence] = '`' do incr fence done;
  let inner = length - 2 * !fence in
  if !fence = 0 || inner <= 0 || String.sub text (length - !fence) !fence <> String.make !fence '`' then None
  else
    let code = String.trim (String.sub text !fence inner) in
    if code = "" || String.contains code '`' then None
    else match String.index_opt code '@' with
      | Some index ->
          (match kind_of_name (String.sub code 0 index) with
           | Some kind -> Some (Some kind, String.sub code (index + 1) (String.length code - index - 1))
           | None -> Some (None, code))
      | None -> Some (None, code)

let label_bytes block label =
  let location = Cmarkit.Meta.textloc (Cmarkit.Label.meta label) in
  if Cmarkit.Textloc.is_none location then 0, String.length block.text
  else Cmarkit.Textloc.first_byte location, Cmarkit.Textloc.last_byte location + 1

let describe (entity : entity) = "the " ^ kind_name entity.kind ^ " " ^ Ident.to_string entity.name

let listing conjunction values =
  match List.rev values with
  | [] -> ""
  | [only] -> only
  | last :: preceding ->
      String.concat ", " (List.rev preceding) ^ " " ^ conjunction ^ " " ^ last

let parse_with ~resolver block =
  Cmarkit.Doc.of_string ~strict:false ~locs:true ~resolver block.text

(* A tag paragraph is a top-level paragraph whose whitespace-separated words
   all begin with [#]. Its words are given with their text offsets. A
   heading's hashes are followed by a space, so it is never one. *)
let tag_words block = function
  | Cmarkit.Block.Paragraph (_, meta) ->
      let location = Cmarkit.Meta.textloc meta in
      if Cmarkit.Textloc.is_none location then None
      else
        let first = Cmarkit.Textloc.first_byte location and stop = Cmarkit.Textloc.last_byte location + 1 in
        let words = ref [] and cursor = ref first in
        let space character = List.mem character [' '; '\t'; '\n'; '\r'] in
        while !cursor < stop do
          if space block.text.[!cursor] then incr cursor
          else begin
            let start = !cursor in
            while !cursor < stop && not (space block.text.[!cursor]) do incr cursor done;
            words := (start, !cursor) :: !words
          end
        done;
        let words = List.rev !words in
        if words <> [] && List.for_all (fun (start, _) -> block.text.[start] = '#') words then Some words else None
  | _ -> None

let top_level doc = match Cmarkit.Doc.block doc with
  | Cmarkit.Block.Blocks (blocks, _) -> blocks
  | single -> [single]

let has_content block =
  if String.trim block.text = "" then false
  else if not (String.contains block.text '#') then true
  else
    let document = parse_with ~resolver:Cmarkit.Label.default_resolver block in
    List.exists (fun paragraph -> match paragraph with
        | Cmarkit.Block.Blank_line _ -> false
        | _ -> Option.is_none (tag_words block paragraph)) (top_level document)

let name_character allowed character = (character >= 'a' && character <= 'z') || (character >= '0' && character <= '9')
                                       || String.contains allowed character

(* [#set] or [#set:key]: a set is lower-case letters, digits and hyphens,
   and a key also admits upper-case letters, dots and underscores. *)
let tag_of_word word =
  let body = String.sub word 1 (String.length word - 1) in
  let set, key = match String.index_opt body ':' with
    | None -> body, None
    | Some colon -> String.sub body 0 colon, Some (String.sub body (colon + 1) (String.length body - colon - 1)) in
  let valid allowed name = name <> "" && String.for_all (name_character allowed) name in
  if valid "-" set && Option.fold key ~none:true ~some:(valid "-._ABCDEFGHIJKLMNOPQRSTUVWXYZ") then Some (set, key) else None

(* TeX that prose shows as written, by text offset with what to say of it:
   a command, or an environment or formula in delimiters documentation does
   not read, reported once at its beginning, outside mathematics; and a
   dollar sign that opens or closes nothing, which is what remains of a
   formula a block split, as a line of it beginning with [+ ] or [- ]
   starts a list. Each text is read in its source, where escapes are still
   written, so [\$] is a dollar sign. *)
let tex_hazards text doc =
  let found = ref [] in
  let report first stop message = found := (first, stop, message) :: !found in
  let letter character = (character >= 'a' && character <= 'z') || (character >= 'A' && character <= 'Z') in
  (* What ends the environment or formula being passed over, which may lie
     in a later text of the same block. *)
  let closing = ref None in
  let scan first stop =
    let cursor = ref first in
    while !cursor < stop do
      let at = !cursor in
      match !closing with
      | Some closer ->
          (match Text.find ~from:at text closer with
           | Some index when index + String.length closer <= stop ->
               cursor := index + String.length closer; closing := None
           | _ -> cursor := stop)
      | None ->
          match text.[at] with
          | '\\' when at + 1 < stop && letter text.[at + 1] ->
              let finish = ref (at + 1) in
              while !finish < stop && letter text.[!finish] do incr finish done;
              let command = String.sub text at (!finish - at) in
              (match String.index_from_opt text !finish '}' with
               | Some close when command = "\\begin" && close < stop && text.[!finish] = '{' ->
                   report at (close + 1) (Printf.sprintf "%s is a TeX environment in prose, shown as written: \
                                                       a TikZ picture belongs in a fenced block whose info string is \
                                                       tikz, and a displayed formula between $$ and $$."
                                            (String.sub text at (close + 1 - at)));
                   closing := Some ("\\end" ^ String.sub text !finish (close + 1 - !finish));
                   cursor := close + 1
               | _ ->
                   report at !finish (Printf.sprintf "%s is TeX in prose, shown as written: put it between $ and $." command);
                   cursor := !finish)
          | '\\' when at + 1 < stop && String.contains "([" text.[at + 1] ->
              let display = text.[at + 1] = '[' in
              report at (at + 2) (Printf.sprintf "\\%c is a TeX delimiter, which documentation does not read: write %s."
                                    text.[at + 1] (if display then "a displayed formula between $$ and $$" else "a formula between $ and $"));
              closing := Some (if display then "\\]" else "\\)");
              cursor := at + 2
          | '\\' -> cursor := at + 2
          | '$' ->
              let finish = if at + 1 < stop && text.[at + 1] = '$' then at + 2 else at + 1 in
              report at finish (Printf.sprintf "This %s opens or closes no formula: a block has split it, perhaps \
                                                a line of it beginning with + or -, which starts a list. Rewrap the \
                                                formula so that no line of it begins a block, or write \\$ for a \
                                                dollar sign." (String.sub text at (finish - at)));
              cursor := finish
          | _ -> incr cursor
    done in
  let inline _ () = function
    | Cmarkit.Inline.Text (_, meta) ->
        let location = Cmarkit.Meta.textloc meta in
        if not (Cmarkit.Textloc.is_none location) then
          scan (Cmarkit.Textloc.first_byte location) (Cmarkit.Textloc.last_byte location + 1);
        Cmarkit.Folder.ret ()
    | _ -> Cmarkit.Folder.default in
  let block _ () _ = closing := None; Cmarkit.Folder.default in
  Cmarkit.Folder.fold_doc (Cmarkit.Folder.make ~block ~inline ()) () doc;
  List.rev !found

let analysed (diagnostic : Diagnostic.t) =
  (* The diagnostic codes are many; this family alone concerns documentation. *)
  diagnostic.severity = Warning && ((match diagnostic.code with
  | Documentation_ambiguous | Documentation_asset | Documentation_bodies | Documentation_diagram | Documentation_link
  | Documentation_member | Documentation_missing | Documentation_tag | Documentation_tex | Documentation_unattached
  | Documentation_unnecessary_allow -> true
  | _ -> false) [@warning "-4"])

let analyse block ~resolve =
  let references = ref [] in
  let diagnostics = ref [] in
  let warn code range message =
    diagnostics := Diagnostic.warning ~code ~phase:Declaration range message :: !diagnostics in
  let resolver = function
    | `Def _ as context -> Cmarkit.Label.default_resolver context
    | `Ref (_, _, (Some _ as definition)) -> definition
    | `Ref (`Image, _, None) -> None
    | `Ref (`Link, label, None) ->
        match written label with
        | None -> None
        | Some (kind, name) ->
            let first, last = label_bytes block label in
            let range = source_range block first last in
            (* No name has an @, so one before an unknown word is a kind
               misspelt, such as theorem for fact. *)
            let unknown_kind = match kind, String.index_opt name '@' with
              | None, Some index -> Some (String.sub name 0 index)
              | _ -> None in
            let candidates = match Ident.of_string_opt name with
              | Some name when Option.is_none unknown_kind -> List.sort_uniq compare_entity (resolve kind name)
              | Some _ | None -> [] in
            let target = match candidates, unknown_kind with
              | _, Some word ->
                  warn Diagnostic.Documentation_link range (Printf.sprintf "%s is not a kind of declaration; write %s."
                    (if word = "" then "An empty word" else word)
                    (listing "or" (List.map (fun (_, spelling) -> spelling ^ "@") kinds)));
                  None
              | [target], None -> Some target
              | [], None ->
                  warn Diagnostic.Documentation_link range (Printf.sprintf "No %s named %s is in scope here."
                    (match kind with Some kind -> kind_name kind | None -> "declaration") name);
                  None
              | several, None ->
                  warn Diagnostic.Documentation_ambiguous range (Printf.sprintf "%s names %s; write %s to choose one." name
                    (listing "and" (List.map describe several))
                    (listing "or" (List.map (fun (entity : entity) -> kind_name entity.kind ^ "@" ^ name) several)));
                  None in
            references := (first, {label = range; written = name; kind; target}) :: !references;
            Some label in
  let doc = parse_with ~resolver block in
  let seen_tags = Hashtbl.create 32 in
  let tags = List.fold_left (fun tags paragraph ->
      match tag_words block paragraph with
      | None -> tags
      | Some words ->
          List.fold_left (fun tags (start, stop) ->
              let range = source_range block start stop in
              match tag_of_word (String.sub block.text start (stop - start)) with
              | None ->
                  warn Diagnostic.Documentation_tag range
                    (Printf.sprintf "%s is not a tag: write # and a set name of lower-case letters, digits and hyphens, \
                                     optionally followed by : and a key." (String.sub block.text start (stop - start)));
                  tags
              | Some (set, key) ->
                  if Hashtbl.mem seen_tags (set, key) then begin
                    warn Diagnostic.Documentation_tag range
                      (Printf.sprintf "%s is already a tag of this documentation." (String.sub block.text start (stop - start)));
                    tags
                  end else (
                    Hashtbl.add seen_tags (set, key) ();
                    {set; key; range} :: tags)) tags words) [] (top_level doc) in
  (* A declaration is named by a link's label; written as its address, it
     would reach the site as a relative address no page has. *)
  let address _ () = function
    | Cmarkit.Inline.Link (link, _) ->
        (match Cmarkit.Inline.Link.reference link with
         | `Inline (definition, _) ->
             Option.iter (fun (destination, meta) ->
                 match String.index_opt destination '@' with
                 | Some index when Option.is_some (kind_of_name (String.sub destination 0 index)) ->
                     let location = Cmarkit.Meta.textloc meta in
                     let first, stop = if Cmarkit.Textloc.is_none location then 0, String.length block.text
                       else Cmarkit.Textloc.first_byte location, Cmarkit.Textloc.last_byte location + 1 in
                     let text = Cmarkit.Inline.to_plain_text ~break_on_soft:false (Cmarkit.Inline.Link.text link)
                                |> List.map (String.concat "") |> String.concat " " in
                     warn Diagnostic.Documentation_link (source_range block first stop)
                       (Printf.sprintf "%s names a declaration as a link's address, which the site does not resolve; \
                                        write [%s][`%s`]." destination text destination)
                 | Some _ | None -> ()) (Cmarkit.Link_definition.dest definition)
         | `Ref _ -> ());
        Cmarkit.Folder.default
    | _ -> Cmarkit.Folder.default in
  Cmarkit.Folder.fold_doc (Cmarkit.Folder.make ~inline:address ()) () doc;
  List.iter (fun (first, stop, message) -> warn Diagnostic.Documentation_tex (source_range block first stop) message)
    (tex_hazards block.text doc);
  {block; references = List.rev !references; tags = List.rev tags}, List.rev !diagnostics

(* Each fenced diagram of a block, in source order, with its language, its
   text and the source extent of its fence. *)
let diagrams block =
  let found = ref [] in
  let block_folder _ () = function
    | Cmarkit.Block.Code_block (code, meta) ->
        Option.iter (fun (language, _, text) ->
            let location = Cmarkit.Meta.textloc meta in
            let first, last = if Cmarkit.Textloc.is_none location then 0, String.length block.text
              else Cmarkit.Textloc.first_byte location, Cmarkit.Textloc.last_byte location + 1 in
            found := (language, text, source_range block first last) :: !found)
          (Diagram.of_code_block code);
        Cmarkit.Folder.ret ()
    | _ -> Cmarkit.Folder.default in
  Cmarkit.Folder.fold_doc (Cmarkit.Folder.make ~block:block_folder ()) ()
    (Cmarkit.Doc.of_string ~strict:false ~locs:true block.text);
  List.rev !found

type external_figure = { path : string; range : Source.range }

let external_figures block =
  List.filter_map (fun (language, text, range) ->
      match language with
      | Diagram.Interactive -> Option.map (fun path -> {path; range}) (Result.to_option (Diagram.asset_path text))
      | Mermaid | Tikz -> None) (diagrams block)

let tikz_pictures block =
  List.filter_map (fun (language, text, range) ->
      if language = Diagram.Tikz then Some (text, range) else None) (diagrams block)

let diagram_errors block =
  let doc = Cmarkit.Doc.of_string ~strict:false ~locs:true block.text in
  let errors = ref [] in
  let check meta code =
    Option.iter (fun (language, caption, text) ->
        let location = Cmarkit.Meta.textloc meta in
        let first, last = if Cmarkit.Textloc.is_none location then 0, String.length block.text
          else Cmarkit.Textloc.first_byte location, Cmarkit.Textloc.last_byte location + 1 in
        let reject message =
          errors := Diagnostic.error ~code:Diagnostic.Documentation_diagram ~phase:Declaration (source_range block first last)
              message :: !errors in
        match Diagram.validate language text with
        | Error message ->
            reject ("This " ^ Diagram.language_name language ^ " diagram is malformed: " ^ message)
        | Ok () when caption = "" ->
            reject ("This " ^ Diagram.language_name language
              ^ " diagram needs a concise caption describing the mathematical point of the figure.")
        | Ok () -> ())
      (Diagram.of_code_block code) in
  let block_folder _ () = function
    | Cmarkit.Block.Code_block (code, meta) -> check meta code; Cmarkit.Folder.ret ()
    | _ -> Cmarkit.Folder.default in
  Cmarkit.Folder.fold_doc (Cmarkit.Folder.make ~block:block_folder ()) () doc;
  List.rev !errors

let source documentation = documentation.block

let references documentation = List.map snd documentation.references

let tags documentation = documentation.tags

type metadata = Text of string | Span of Source.range | Line of int * Source.range
  | Reference of int * reference | Tag of tag

let iter_metadata ?(poll = ignore) visit documentation =
  let emit value = poll (); visit value in
  emit (Text documentation.block.text);
  emit (Span documentation.block.span);
  Array.iteri (fun index range -> emit (Line (documentation.block.starts.(index), range))) documentation.block.lines;
  List.iter (fun (offset, reference) -> emit (Reference (offset, reference))) documentation.references;
  List.iter (fun tag -> emit (Tag tag)) documentation.tags

let parse documentation =
  let references = Hashtbl.create (List.length documentation.references) in
  List.iter (fun (offset, reference) -> Hashtbl.replace references offset reference)
    (List.rev documentation.references);
  let resolver = function
    | `Def _ as context -> Cmarkit.Label.default_resolver context
    | `Ref (_, _, (Some _ as definition)) -> definition
    | `Ref (`Image, _, None) -> None
    | `Ref (`Link, label, None) ->
        let first, _ = label_bytes documentation.block label in
        Option.map (fun reference ->
            Cmarkit.Label.with_meta (Cmarkit.Meta.add reference_key reference (Cmarkit.Label.meta label)) label)
          (Hashtbl.find_opt references first) in
  let doc = parse_with ~resolver documentation.block in
  let blocks = List.filter (fun paragraph -> tag_words documentation.block paragraph = None) (top_level doc) in
  Cmarkit.Doc.make ~defs:(Cmarkit.Doc.defs doc) (Cmarkit.Block.Blocks (blocks, Cmarkit.Meta.none))

let map_ranges f documentation =
  let block = documentation.block in
  {block = {block with span = f block.span; lines = Array.map f block.lines};
   references = List.map (fun (offset, reference) -> offset, {reference with label = f reference.label})
       documentation.references;
   tags = List.map (fun (tag : tag) -> {tag with range = f tag.range}) documentation.tags}

let equal a b =
  (* Two loads of one unchanged source, such as the checked text of an edit
     and the file it was written to, are snapshots of different versions. *)
  let same_range = Source.same_extent in
  let same_target x y = match x, y with
    | None, None -> true
    | Some x, Some y -> compare_entity x y = 0
    | _ -> false in
  a.block.text = b.block.text && same_range a.block.span b.block.span
  && Array.length a.block.lines = Array.length b.block.lines
  && Array.for_all2 same_range a.block.lines b.block.lines
  && List.equal (fun (i, x) (j, y) -> i = j && same_range x.label y.label && x.written = y.written
                                      && x.kind = y.kind && same_target x.target y.target)
    a.references b.references
  && List.equal (fun x y -> x.set = y.set && x.key = y.key && same_range x.range y.range) a.tags b.tags

(* {1 Theory images} *)

module C = Image_codec

let kind_code kind =
  let rec find index = function
    | [] -> invalid_arg "Documentation: unknown kind"
    | (candidate, _) :: rest -> if candidate = kind then index else find (index + 1) rest in
  find 0 kinds

let read_kind reader =
  match List.nth_opt kinds (C.read_int reader) with Some (kind, _) -> kind | None -> C.malformed "documentation kind"

let write_entity writer (entity : entity) = C.int writer (kind_code entity.kind); C.ident writer entity.name

let read_entity reader : entity = let kind = read_kind reader in {kind; name = C.read_ident reader}

let write writer documentation =
  let block = documentation.block in
  C.range writer block.span;
  C.list C.range writer (Array.to_list block.lines);
  C.list C.int writer (Array.to_list block.starts);
  C.string writer block.text;
  C.list (fun writer (offset, reference) ->
      C.int writer offset; C.range writer reference.label; C.string writer reference.written;
      C.option (fun writer kind -> C.int writer (kind_code kind)) writer reference.kind;
      C.option write_entity writer reference.target) writer documentation.references;
  C.list (fun writer tag -> C.string writer tag.set; C.option C.string writer tag.key; C.range writer tag.range)
    writer documentation.tags

let read reader =
  let span = C.read_range reader in
  let lines = Array.of_list (C.read_list C.read_range reader) in
  let starts = Array.of_list (C.read_list C.read_int reader) in
  let text = C.read_string reader in
  if Array.length lines <> Array.length starts then C.malformed "documentation block";
  let references = C.read_list (fun reader ->
      let offset = C.read_int reader in
      let label = C.read_range reader in
      let written = C.read_string reader in
      let kind = C.read_option read_kind reader in
      let target = C.read_option read_entity reader in
      offset, {label; written; kind; target}) reader in
  let tags = C.read_list (fun reader ->
      let set = C.read_string reader in
      let key = C.read_option C.read_string reader in
      {set; key; range = C.read_range reader}) reader in
  {block = {span; lines; starts; text}; references; tags}

let theory_links tokens =
  let rec blocks current found = function
    | (token : Lexer.token) :: rest when Lexer.is_documentation token.kind -> blocks (token :: current) found rest
    | rest ->
        let found = if current = [] then found else
            let parsed, _ = analyse (block (List.rev current)) ~resolve:(fun _ _ -> []) in
            List.fold_left (fun found reference ->
                if reference.kind <> Some Theory then found
                else
                  match Theory_name.of_string_opt reference.written with
                  | Some name when List.length (Theory_name.components name) > 1 -> reference.written :: found
                  | Some _ | None -> found) found (references parsed) in
        match rest with [] -> found | _ :: rest -> blocks [] found rest in
  List.sort_uniq String.compare (blocks [] [] (Array.to_list tokens))
