[@@@warning "+4"]

(** Tag pages; see the interface. *)
open Graded

let plural count noun = Printf.sprintf "%d %s%s" count noun (if count = 1 then "" else "s")

type row = {head : Html.t; body : Html.t}

let row cards (item : Tag_index.item) =
  let entity = item.entity in
  let index = Entity_card.index cards in
  let kind = match Entity_card.keyword cards entity with
    | Some keyword -> keyword
    | None -> Documentation.kind_name entity.kind in
  let open Html in
  let name = text (Ident.to_string entity.name) in
  let name = match Entity_index.href index entity with
    | Some href -> element "a" ~attributes:["class", "name"; "href", href] name
    | None -> element "span" ~attributes:["class", "name"] name in
  let source = element "a" ~attributes:["class", "source-link"; "href", Printf.sprintf "%s#L%d" (Entity_index.source_page item.theory) item.line;
                                        "title", Printf.sprintf "Source, line %d" item.line] (text "Source") in
  let id = "elaborated:" ^ Entity_index.key entity in
  let signature = match Entity_card.written_statement cards entity with
    | Some statement when entity.kind <> Theory -> element "pre" ~attributes:["class", "sig"] statement ++ markup "\n"
    | _ -> empty in
  let toggle, elaboration = match Entity_card.statement cards entity with
    | Some statement when entity.kind = Fact ->
        element "button" ~attributes:["class", "toggle"; "type", "button"; "aria-expanded", "false"; "aria-controls", id]
          (text "Elaborated"),
        markup "<div class=\"expander elaboration\" id=\"" ++ attribute id ++ markup "\" hidden>"
        ++ markup "<div class=\"label\">Elaborated statement</div>" ++ element "pre" ~attributes:["class", "sig"] statement
        ++ markup "</div>\n"
    | _ -> empty, empty in
  {head = element "span" ~attributes:["class", "kind"] (text kind) ++ name
          ++ concat (List.map Grades.badge (Entity_card.grades cards entity));
   body = element "span" ~attributes:["class", "actions"] (toggle ++ source) ++ markup "</div>\n" ++ signature ++ elaboration}

let content tagged rows (set : Tag_registry.set) =
  let path = Tag_registry.page set in
  let registry = Tag_index.registry tagged in
  let items = Tag_index.members tagged set in
  let area (item : Tag_index.item) = List.hd (Theory_name.components item.theory) in
  let areas = List.sort_uniq String.compare (List.map area items) in
  let buffer = Html.buffer 8192 in
  let add = Html.add buffer in
  add Html.(markup "<header class=\"theory\">\n<p class=\"eyebrow\">List</p>\n" ++ element "h1" (text set.title) ++ markup "\n"
            ++ element "p" ~attributes:["class", "meta"]
              (text (plural (List.length items) "declaration")
               ++ (* A keyless set has no external list to link. *)
               if set.link = "" then empty
               else text " · " ++ element "a" ~attributes:["href", set.link; "rel", "noopener"] (text "the list itself"))
            ++ markup "\n</header>\n");
  List.iter (fun name ->
      let members = List.filter (fun item -> area item = name) items in
      add Html.(markup "<section class=\"area\" id=\"" ++ attribute ("area-" ^ name) ++ markup "\">\n"
                ++ element "h2" (element "a" ~attributes:["href", Layout.self ~path ("area-" ^ name)] (text name)
                                 ++ element "span" ~attributes:["class", "count"] (text (plural (List.length members) "declaration")))
                ++ markup "\n<ul class=\"tagged\">\n");
      List.iter (fun (item : Tag_index.item) ->
          let row = rows item in
          let own = List.filter (fun (tag : Documentation.tag) -> tag.set = set.name) item.tags in
          add Html.(element "li" ~attributes:["class", "tagged-item"]
                      (markup "<div class=\"decl-head\">" ++ row.head ++ Tag_registry.badges registry own ++ row.body)
                    ++ markup "\n")) members;
      add (Html.markup "</ul>\n</section>\n")) areas;
  let outline = Html.(markup "<ol>\n" ++ concat (List.map (fun name ->
      element "li" ~attributes:["class", "level-2"] (element "a" ~attributes:["href", Layout.self ~path ("area-" ^ name)] (text name))
      ++ markup "\n") areas) ++ markup "</ol>\n") in
  {Page_content.path; title = set.title;
   description = Printf.sprintf "The %s of the library tagged from %s."
       (plural (List.length items) "declaration") set.title;
   outline = Some outline;
   trail = [Html.markup "<a href=\"index.html#lists\">Lists</a>";
            Html.element "span" ~attributes:["aria-current", "page"] (Html.text set.title)];
   theory = None; body_html = Html.contents buffer}
