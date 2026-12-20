[@@@warning "+4"]

(** Source pages; see the interface. *)
open Graded

let trail index theory = Theory_page.trail index theory ~current:false @ [Html.markup "<span aria-current=\"page\">source</span>"]

let content cards theory (checked : Theory_document.Presentation.t) prepared =
  let index = Entity_card.index cards in
  let source = checked.document.source in
  let text = Source.text source in
  let path = Entity_index.source_page theory in
  let linker : Documentation_html.linker =
    {href = Entity_index.href index; referenced = Entity_card.cites cards; popups = true; deferred = true} in
  (* Where each shown declaration begins: how many lines it spans and the
     declaration its theory's page anchors it by. *)
  let starts = Hashtbl.create 64 in
  List.iter (fun ((command : Theory_syntax.command), (result : Theory_document.Presentation.result)) ->
      match Entity_index.primary command result.declared with
      | Some entity when Entity_index.shown command.node ->
          let stop = ref command.range.stop in
          while !stop > command.range.start && String.contains " \t\r\n" text.[!stop - 1] do decr stop done;
          let first = Entity_index.source_line command in
          let last = (Source.position source !stop).line + 1 in
          if not (Hashtbl.mem starts first) then Hashtbl.replace starts first (max 1 (last - first + 1), entity)
      | _ -> ()) (Entity_index.commands theory checked);
  let lines = Source_html.line_spans prepared in
  let file = String.concat "/" (Graded.Theory_name.components theory) ^ ".grd" in
  (* A listing is about eight times the size of its source; a buffer that
     never grows leaves no garbage the size of the page behind. *)
  let buffer = Html.buffer (8 * String.length text + 4096) in
  let add markup = Html.add buffer (Html.markup markup) and put = Html.add buffer in
  add "<header class=\"theory source-header\">\n";
  add "<p class=\"eyebrow\">Source</p>\n";
  put Html.(element "h1" (Layout.breakable (Theory_name.to_string theory)) ++ markup "\n");
  put Html.(element "p" ~attributes:["class", "meta"]
              (element "code" (text file)
               ++ text (Printf.sprintf " · %d line%s · " (Array.length lines) (if Array.length lines = 1 then "" else "s"))
               ++ element "a" ~attributes:["href", Entity_index.page theory] (text "documentation"))
            ++ markup "\n");
  add "</header>\n";
  add "<div class=\"listing\" role=\"region\" aria-label=\"";
  put (Html.attribute ("Source of " ^ Theory_name.to_string theory));
  add "\" tabindex=\"0\"><pre class=\"code\"><code>";
  Array.iteri (fun position (first, last) ->
      let number = position + 1 in
      let declaration = Hashtbl.find_opt starts number in
      (* The stylesheet numbers the lines, for sight and for assistive
         technology alike, and the page's script makes a number lead to its
         line. *)
      add "<span class=\"line\" id=\"L";
      put (Html.int number);
      add "\"";
      Option.iter (fun (count, _) -> add " data-lines=\""; put (Html.int count); add "\"") declaration;
      add ">";
      (match declaration with
       | Some (_, (entity : Documentation.entity)) ->
           Option.iter (fun href ->
               put (Html.element "a" ~attributes:["class", "to-doc"; "href", href; "title", "Documentation";
                                                  "aria-label", "Documentation of " ^ Ident.basename entity.name] Html.empty))
             (Entity_index.href index entity)
       | None -> ());
      add "<span class=\"lt\">";
      Source_html.add buffer prepared linker first last;
      add "\n</span></span>") lines;
  add "</code></pre></div>\n";
  let trail = trail index theory in
  let description = match Theory_page.description (Theory.documentation checked.theory (Documentation.theory_entity theory)) with
    | "" -> "The source of " ^ Theory_name.to_string theory ^ "."
    | summary -> "The source of " ^ Theory_name.to_string theory ^ ": " ^ summary in
  {Page_content.path; title = Theory_name.to_string theory ^ " source"; description; outline = None; trail;
   theory = Some (Theory_name.to_string theory); body_html = Html.contents buffer}
