[@@@warning "+4"]

(** Documentation as hover Markdown; see the interface. *)
open Graded

let percent text =
  let buffer = Buffer.create (String.length text) in
  String.iter (fun character -> match character with
      | 'A'..'Z' | 'a'..'z' | '0'..'9' | '-' | '.' | '_' | '~' -> Buffer.add_char buffer character
      | _ -> Buffer.add_string buffer (Printf.sprintf "%%%02X" (Char.code character))) text;
  Buffer.contents buffer

let escape text =
  let buffer = Buffer.create (String.length text) in
  String.iter (fun character ->
      if Char.code character < 128 && String.contains "\\`*_{}[]()<>#+-.!|~$&\"'" character then Buffer.add_char buffer '\\';
      Buffer.add_char buffer character) text;
  Buffer.contents buffer

let longest_run character text =
  let longest = ref 0 and current = ref 0 in
  String.iter (fun c -> if c = character then (incr current; longest := max !longest !current) else current := 0) text;
  !longest

let code text =
  let fence = String.make (longest_run '`' text + 1) '`' in
  let pad = if text <> "" && (text.[0] = '`' || text.[String.length text - 1] = '`') then " " else "" in
  fence ^ pad ^ text ^ pad ^ fence

let fence ?(language = "") text =
  let fence = String.make (max 3 (longest_run '`' text + 1)) '`' in
  fence ^ language ^ "\n" ^ text ^ "\n" ^ fence

let maths display tex =
  "![" ^ escape tex ^ "](graded-math:" ^ (if display then "display," else "inline,") ^ percent tex ^ ")"

let inline context = function
  | Cmarkit.Inline.Link (link, _) ->
      (match Documentation.link_reference link with
       | None -> false
       | Some (reference : Documentation.reference) ->
           let text = match Cmarkit.Inline.Link.reference link with
             | `Ref ((`Shortcut | `Collapsed), _, _) -> None
             | _ -> Some (Cmarkit.Inline.Link.text link) in
           let shown context = match text with
             | Some text -> Cmarkit_renderer.Context.inline context text
             | None -> Cmarkit_renderer.Context.string context (code reference.written) in
           (match reference.target with
            | None -> shown context
            | Some target ->
                Cmarkit_renderer.Context.byte context '[';
                shown context;
                Cmarkit_renderer.Context.string context ("](graded:" ^ Documentation.kind_name target.kind ^ "/"
                                                        ^ percent (Ident.to_string target.name) ^ ")"));
           true)
  | Cmarkit.Inline.Ext_math_span (span, _) ->
      Cmarkit_renderer.Context.string context
        (maths (Cmarkit.Inline.Math_span.display span) (Cmarkit.Inline.Math_span.tex span));
      true
  | _ -> false

let block context = function
  | Cmarkit.Block.Ext_math_block (block, _) ->
      let tex = String.concat "\n" (List.map (fun (line, _) -> line) (Cmarkit.Block.Code_block.code block)) in
      Cmarkit_commonmark.newline context;
      Cmarkit_commonmark.indent context;
      Cmarkit_renderer.Context.string context (maths true tex);
      true
  | Cmarkit.Block.Code_block (code, _) ->
      (match Diagram.of_code_block code with
       | None -> false
       | Some (language, caption, _) ->
           let kind = match language with Diagram.Tikz -> "TikZ" | Mermaid -> "Mermaid" | Interactive -> "interactive" in
           Cmarkit_commonmark.newline context;
           Cmarkit_commonmark.indent context;
           Cmarkit_renderer.Context.string context
             ("*" ^ (if caption = "" then "A " ^ kind ^ " figure" else "Figure: " ^ escape caption)
              ^ ", drawn on the documentation site.*");
           true)
  | _ -> false

(* Built when the module is initialised, not on first use: hovers are
   rendered on several domains, and a [lazy] value raises [Lazy.Undefined]
   in a domain that forces it while another is. *)
let renderer = Cmarkit_renderer.compose (Cmarkit_commonmark.renderer ()) (Cmarkit_renderer.make ~inline ~block ())

let render documentation =
  let body = Cmarkit_renderer.doc_to_string renderer (Documentation.parse documentation) in
  match Documentation.tags documentation with
  | [] -> body
  | tags ->
      let listed = "*Tagged* " ^ String.concat ", " (List.map (fun tag -> code ("#" ^ Documentation.tag_to_string tag)) tags) in
      if String.trim body = "" then listed else String.trim body ^ "\n\n" ^ listed
