[@@@warning "+4"]

(** Documentation as HTML; see the interface. *)
open Graded

type linker = {
  href : Documentation.entity -> string option;
  referenced : Documentation.entity -> unit;
  popups : bool;
  deferred : bool;
}

let code text = Html.element "code" (Layout.breakable text)

let maths element display tex =
  Html.element element ~attributes:["class", if display then "tex display" else "tex"] (Html.text tex)

(* Cmarkit's renderer writes strings: HTML built here joins them as its
   bytes. *)
let write context html = Cmarkit_renderer.Context.string context (Html.to_string html)

(* Whether a link's target names the declaration whose popup it opens, as
   site.js reads it: the fragment of a declaration on its page, or the page
   of a theory. *)
let named (target : Documentation.entity) href =
  match String.index_opt href '#' with
  | Some hash -> String.sub href (hash + 1) (String.length href - hash - 1) = Html.fragment (Entity_index.key target)
  | None -> Documentation.named_theory target |> Option.fold ~none:false ~some:(fun theory -> href = Entity_index.page theory)

let tags ?expansion ~popups target href =
  let open Html in
  (* Another site's declaration opens no popup here. *)
  let popups = popups && not (Option.fold ~none:false ~some:Entity_index.elsewhere href) in
  let attributes =
    if not popups then empty
    else (match href with
        | Some href when named target href -> markup " data-e"
        | _ -> markup " data-e=\"" ++ attribute (Entity_index.key target) ++ markup "\"")
         ++ Option.fold ~none:empty ~some:(fun text -> markup " data-expansion=\"" ++ attribute text ++ markup "\"") expansion in
  match href with
  | Some href -> markup "<a class=\"ref\" href=\"" ++ attribute href ++ markup "\"" ++ attributes ++ markup ">", markup "</a>"
  | None -> markup "<span class=\"ref\"" ++ attributes ++ markup ">", markup "</span>"

(* A deferred reference to a theory: comments naming it, whether its link
   opens popups, and which end of the reference each is. A theory's name
   holds no character that HTML or JSON escapes, nor [-->]. *)
let deferred_opening = "<!--graded-theory:"
let deferred_closing = "<!--graded-theory-end:"

let link_tags ?expansion linker target =
  if linker.popups then linker.referenced target;
  (* Whether a theory has a page here is known once every theory is; the
     page of one published elsewhere is known now. *)
  match Documentation.named_theory target, expansion with
  | Some theory, None when linker.deferred && not (Option.fold ~none:false ~some:Entity_index.elsewhere (linker.href target)) ->
      let name = Html.text (Theory_name.to_string theory) in
      Html.(markup "<!--graded-theory:" ++ (if linker.popups then markup "e:" else markup "n:") ++ name ++ markup "-->",
            markup "<!--graded-theory-end:" ++ name ++ markup "-->")
  | Some _, (None | Some _) | None, (None | Some _) -> tags ?expansion ~popups:linker.popups target (linker.href target)

let resolve_theories ~written ?(json = false) text =
  match Text.find text "<!--graded-theory" with
  | None -> text
  | Some _ ->
      let buffer = Buffer.create (String.length text + 256) in
      let length = String.length text in
      let add tag =
        let tag = Html.to_string tag in
        if json then String.iter (function
            | '"' -> Buffer.add_string buffer "\\\""
            | '\\' -> Buffer.add_string buffer "\\\\"
            | character -> Buffer.add_char buffer character) tag
        else Buffer.add_string buffer tag in
      let malformed () = Publication_error.fail "documentation: a malformed deferred theory reference" in
      let rec copy from =
        match Text.find ~from text "<!--graded-theory" with
        | None -> Buffer.add_substring buffer text from (length - from)
        | Some start ->
            Buffer.add_substring buffer text from (start - from);
            let stop = match Text.find ~from:start text "-->" with Some stop -> stop | None -> malformed () in
            let marker = String.sub text start (stop - start) in
            let named prefix =
              let name = String.sub marker (String.length prefix) (String.length marker - String.length prefix) in
              match Theory_name.of_string name with
              | theory -> theory
              | exception Refusal.Refused _ -> malformed () in
            let reference theory = Documentation.theory_entity theory in
            let href theory = if written theory then Some (Entity_index.page theory) else None in
            (if String.starts_with ~prefix:deferred_closing marker then
               let theory = named deferred_closing in
               add (snd (tags ~popups:false (reference theory) (href theory)))
             else if String.starts_with ~prefix:(deferred_opening ^ "e:") marker then
               let theory = named (deferred_opening ^ "e:") in
               add (fst (tags ~popups:true (reference theory) (href theory)))
             else if String.starts_with ~prefix:(deferred_opening ^ "n:") marker then
               let theory = named (deferred_opening ^ "n:") in
               add (fst (tags ~popups:false (reference theory) (href theory)))
             else malformed ());
            copy (stop + 3) in
      copy 0;
      Buffer.contents buffer

let link linker target shown = let opening, closing = link_tags linker target in Html.(opening ++ shown ++ closing)

let plain_text ?limit html =
  let buffer = Buffer.create (String.length html) in
  let length = String.length html in
  let rec scan position =
    if position >= length then () else
    if html.[position] <> '<' then (Buffer.add_char buffer html.[position]; scan (position + 1))
    else match String.index_from_opt html position '>' with
      | None -> ()
      | Some stop ->
          let tag = String.sub html position (stop - position + 1) in
          if String.starts_with ~prefix:"<pre class=\"tikz" tag || String.starts_with ~prefix:"<pre class=\"mermaid" tag then
            (match Text.find ~from:(stop + 1) html "</pre>" with
             | Some finish -> scan (finish + 6)
             | None -> ())
          else if String.starts_with ~prefix:"<span class=\"tex" tag || String.starts_with ~prefix:"<div class=\"tex" tag then
            (match String.index_from_opt html (stop + 1) '<' with
             | Some finish ->
                 Buffer.add_string buffer (Maths_text.of_tex (Html.unescape (String.sub html (stop + 1) (finish - stop - 1))));
                 scan finish
             | None -> scan (stop + 1))
          else begin
            if List.mem tag ["</p>"; "</div>"; "</li>"; "</h1>"; "</h2>"; "</h3>"; "</h4>"; "</h5>"; "</h6>"; "<br />"; "<br>"]
            then Buffer.add_char buffer ' ';
            scan (stop + 1)
          end in
  scan 0;
  let text = Html.unescape (Buffer.contents buffer) in
  let words = String.split_on_char ' ' (String.map (function '\n' | '\t' | '\r' -> ' ' | other -> other) text) in
  let text = String.concat " " (List.filter (( <> ) "") words) in
  Option.fold ~none:text ~some:(fun bytes -> Text.truncate ~bytes text) limit

let plain ?limit html = plain_text ?limit (Html.to_string html)

let slug title =
  let buffer = Buffer.create (String.length title) in
  String.iter (fun character -> match Char.lowercase_ascii character with
      | 'a'..'z' | '0'..'9' | '_' | '-' as c -> Buffer.add_char buffer c
      | ' ' -> Buffer.add_char buffer '-'
      | c when Char.code c >= 128 -> Buffer.add_char buffer c
      | _ -> ()) (String.trim title);
  match Buffer.contents buffer with "" -> "section" | id -> id

(* A reference reads as its link text, or, written as a bare [[`name`]], as
   the name in code. It links where the declaration is written and carries
   the declaration's popup either way. *)
let inline linker context = function
  | Cmarkit.Inline.Code_span (span, _) ->
      write context (code (Cmarkit.Inline.Code_span.code span));
      true
  | Cmarkit.Inline.Link (link, _) ->
      (match Documentation.link_reference link with
       | None -> false
       | Some (reference : Documentation.reference) ->
           let shown () = match Cmarkit.Inline.Link.reference link with
             | `Ref ((`Shortcut | `Collapsed), _, _) -> write context (code reference.written)
             | _ -> Cmarkit_renderer.Context.inline context (Cmarkit.Inline.Link.text link) in
           (match reference.target with
            | None -> shown ()
            | Some target ->
                let opening, closing = link_tags linker target in
                write context opening;
                shown ();
                write context closing);
           true)
  | Cmarkit.Inline.Ext_math_span (span, _) ->
      write context (maths "span" (Cmarkit.Inline.Math_span.display span) (Cmarkit.Inline.Math_span.tex span));
      true
  | _ -> false

(* A diagram is a figure. Its text waits, escaped, in a [<pre>]: a TikZ
   picture for the site's drawing pass, which replaces it with the picture,
   and a Mermaid diagram for the page's script, which draws it in place.
   Either reads as its source where it is not drawn. The caption is a line
   of Markdown, so it may hold mathematics; its alternative text is the
   caption as a reader sees it, without the Markdown or TeX markup. *)
let rec block heading anchor link linker context = function
  | Cmarkit.Block.Heading (h, _) ->
      let title = Cmarkit.Block.Heading.inline h in
      let shown = inline_html_for_heading context title in
      let level, id = heading (Cmarkit.Block.Heading.level h) (plain_text shown) in
      (* A linked title keeps its own link; nesting it inside a permalink
         would produce invalid, inaccessible anchors. The outline still
         provides the section's permalink. *)
      let linked = Text.contains shown "<a " in
      write context Html.(markup "<h" ++ int level ++ markup " id=\"" ++ attribute id ++ markup "\">");
      if not linked then write context Html.(markup "<a href=\"" ++ attribute (anchor id) ++ markup "\">");
      Cmarkit_renderer.Context.string context shown;
      if not linked then write context (Html.markup "</a>");
      write context Html.(markup "</h" ++ int level ++ markup ">\n");
      true
  | Cmarkit.Block.Ext_table _ as table ->
      write context (Html.markup "<div class=\"doc-table\" role=\"region\" aria-label=\"Documentation table\" tabindex=\"0\">");
      ignore (Cmarkit_renderer.block (Cmarkit_html.renderer ~safe:true ()) context table);
      write context (Html.markup "</div>\n");
      true
  | Cmarkit.Block.Ext_math_block (block, _) ->
      let tex = String.concat "\n" (List.map (fun (line, _) -> line) (Cmarkit.Block.Code_block.code block)) in
      write context Html.(maths "div" true tex ++ markup "\n");
      true
  | Cmarkit.Block.Code_block (code, _) ->
      (match Graded.Diagram.of_code_block code with
       | None -> false
       | Some (language, caption, text) ->
           let name = Graded.Diagram.language_name language in
           let inner = if caption = "" then "" else
               let rendered = String.trim (rendered ?link linker (Cmarkit.Doc.of_string ~strict:false caption)) in
               if String.starts_with ~prefix:"<p>" rendered && String.ends_with ~suffix:"</p>" rendered
               then String.sub rendered 3 (String.length rendered - 7) else rendered in
           let alt = match plain_text inner with "" -> "A diagram" | text -> text in
           let picture = match language with
             | Diagram.Interactive ->
                 let path = String.trim text in
                 Html.(element "div" ~attributes:["class", "interactive-figure"; "data-script", path]
                         (void "img" ~attributes:["class", "figure-preview"; "src", Diagram.preview_path path; "alt", alt]
                          ++ markup "<div class=\"figure-stage\" hidden></div>"))
             | Mermaid | Tikz -> Html.element "pre" ~attributes:["class", name; "data-alt", alt] (Html.text text) in
           write context Html.(markup "<figure class=\"diagram\">" ++ picture);
           (* The caption is Cmarkit's own rendering, as the text around it is. *)
           if inner <> "" then begin
             write context (Html.markup "<figcaption>");
             Cmarkit_renderer.Context.string context inner;
             write context (Html.markup "</figcaption>")
           end;
           write context (Html.markup "</figure>\n");
           true)
  | _ -> false

and inline_html_for_heading context text =
  let buffer = Cmarkit_renderer.Context.buffer context in
  let start = Buffer.length buffer in
  Cmarkit_renderer.Context.inline context text;
  let rendered = Buffer.sub buffer start (Buffer.length buffer - start) in
  Buffer.truncate buffer start;
  rendered

(* Cmarkit's own output: its safe renderer, which drops raw HTML, with the
   extensions above. *)
and rendered ?heading ?(anchor = fun id -> "#" ^ Html.fragment id) ?link linker doc =
  let doc = match link with
    | None -> doc
    | Some destination ->
        let rewrite mapper image link meta =
          if Documentation.link_reference link <> None then Cmarkit.Mapper.default else
          match Cmarkit.Inline.Link.reference_definition (Cmarkit.Doc.defs doc) link with
          | Some (Cmarkit.Link_definition.Def (definition, definition_meta)) ->
              (match Cmarkit.Link_definition.dest definition with
               | None -> Cmarkit.Mapper.default
               | Some (target, target_meta) ->
                   let target = destination ~image target in
                   let definition = Cmarkit.Link_definition.make ~dest:(target, target_meta)
                       ?title:(Cmarkit.Link_definition.title definition) () in
                   let text = Option.value ~default:Cmarkit.Inline.empty
                       (Cmarkit.Mapper.map_inline mapper (Cmarkit.Inline.Link.text link)) in
                   let link = Cmarkit.Inline.Link.make text (`Inline (definition, definition_meta)) in
                   Cmarkit.Mapper.ret (if image then Cmarkit.Inline.Image (link, meta) else Cmarkit.Inline.Link (link, meta)))
          | _ -> Cmarkit.Mapper.default in
        let inline mapper = function
          | Cmarkit.Inline.Link (link, meta) -> rewrite mapper false link meta
          | Cmarkit.Inline.Image (link, meta) -> rewrite mapper true link meta
          | _ -> Cmarkit.Mapper.default in
        Cmarkit.Mapper.map_doc (Cmarkit.Mapper.make ~inline ()) doc in
  let minimum = Cmarkit.Folder.fold_doc (Cmarkit.Folder.make ~block:(fun _ smallest -> function
      | Cmarkit.Block.Heading (h, _) -> `Fold (min smallest (Cmarkit.Block.Heading.level h))
      | _ -> `Default) ()) 6 doc in
  let used = Hashtbl.create 8 in
  let heading = Option.value heading ~default:(fun level title ->
      let base = slug title in
      let rec fresh n = let id = if n = 1 then base else base ^ "-" ^ string_of_int n in
        if Hashtbl.mem used id then fresh (n + 1) else (Hashtbl.add used id (); id) in
      min 6 (level + 1), fresh 1) in
  let renderer = Cmarkit_renderer.compose (Cmarkit_html.renderer ~safe:true ())
      (Cmarkit_renderer.make ~inline:(inline linker) ~block:(block (fun level title -> heading (level - minimum + 1) title) anchor link linker) ()) in
  Cmarkit_renderer.doc_to_string renderer doc

let render ?heading ?anchor ?link linker doc = Html.trusted (rendered ?heading ?anchor ?link linker doc)

let summary linker doc =
  let rec first = function
    | Cmarkit.Block.Paragraph _ as paragraph -> Some paragraph
    | Cmarkit.Block.Blocks (blocks, _) -> List.find_map first blocks
    | _ -> None in
  match first (Cmarkit.Doc.block doc) with
  | None -> Html.empty
  | Some paragraph -> render linker (Cmarkit.Doc.make ~defs:(Cmarkit.Doc.defs doc) paragraph)

let inline_html linker ?(code = fun _ -> None) text =
  let spans _ context = function
    | Cmarkit.Inline.Code_span (span, _) ->
        (match code (Cmarkit.Inline.Code_span.code span) with
         | Some html -> write context html; true
         | None -> false)
    | other -> inline linker context other in
  let renderer = Cmarkit_renderer.compose (Cmarkit_html.renderer ~safe:true ())
      (Cmarkit_renderer.make ~inline:(spans ()) ()) in
  let html = String.trim (Cmarkit_renderer.doc_to_string renderer
                            (Cmarkit.Doc.make (Cmarkit.Block.Paragraph (Cmarkit.Block.Paragraph.make text, Cmarkit.Meta.none)))) in
  Html.trusted (if String.starts_with ~prefix:"<p>" html && String.ends_with ~suffix:"</p>" html
                then String.sub html 3 (String.length html - 7) else html)
