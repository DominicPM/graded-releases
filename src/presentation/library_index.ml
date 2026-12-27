[@@@warning "+4"]

(** The front page, its overview of the library, and the library tree; see the interface. *)
open Graded

let heading id title =
  Html.(element "h2" ~attributes:["id", id] (element "a" ~attributes:["href", "#" ^ id] (text title)) ++ markup "\n")

let lede documentation =
  let html = Html.to_string documentation in
  let length = String.length html in
  let rec find from =
    match String.index_from_opt html from '<' with
    | Some at when at + 3 < length && html.[at + 1] = 'h' && html.[at + 2] >= '1' && html.[at + 2] <= '6'
                   && (html.[at + 3] = ' ' || html.[at + 3] = '>') -> Some at
    | Some at -> find (at + 1)
    | None -> None in
  match find 0 with
  | Some at -> Html.cut documentation at
  | None -> documentation, Html.empty

type overview = {results : Html.t; outline : Html.t; lists : Html.t; subjects : Html.t}

let overview index ~grades ~tags ~roots ~catalogue linker =
  let subjects = Subject_page.subjects index ~roots in
  let results, report = match catalogue with
    | [] -> Html.empty, {Catalogue.unresolved = []; misgraded = []}
    | areas -> Catalogue.render ~subjects:(List.map (fun (subject : Subject_page.t) -> subject.name) subjects) index ~grades linker areas in
  let lists = match Tag_index.registry tags with
    | [] -> Html.empty
    | registry ->
        Html.(markup "<ul class=\"lists\">\n" ++ concat (List.map (fun (set : Tag_registry.set) ->
            let count = List.length (Tag_index.members tags set) in
            element "li" (element "a" ~attributes:["href", Tag_registry.page set] (text set.title)
                          ++ element "span" ~attributes:["class", "count"]
                            (text (Printf.sprintf "%d declaration%s" count (if count = 1 then "" else "s")))
                          ++ (* A keyless set has no external list to link. *)
                          if set.link = "" then empty
                          else element "a" ~attributes:["class", "external"; "href", set.link; "rel", "noopener"]
                              (text "the list itself"))
            ++ markup "\n") registry) ++ markup "</ul>\n") in
  {results; outline = Catalogue.outline catalogue; lists;
   subjects = Subject_page.rows subjects}, report

let content index ~referenced ~grades ~tags ~roots ~catalogue ~introduction =
  let linker : Documentation_html.linker = {href = Entity_index.href index; referenced; popups = true; deferred = true} in
  let theories = Entity_index.theories index in
  let buffer = Html.buffer 65536 in
  let add = Html.add buffer in
  (* The first root's documentation leads the page; its own title, where
     it begins with one, is the page's. *)
  let article_outline = ref [] in
  let reserved = ["main"; "sidebar"; "tab-contents"; "tab-library"; "panel-contents";
      "panel-library"; "graded-search"; "graded-results"; "graded-popup"; "graded-status";
      "notable-results"; "about"; "lists"; "subjects"]
    @ List.map (fun area -> Catalogue.anchor area.Catalogue.title) catalogue in
  let used_ids = Hashtbl.create 32 in
  List.iter (fun id -> Hashtbl.replace used_ids id ()) reserved;
  let fresh_id title =
    let base = Documentation_html.slug title in
    let rec fresh n = let id = if n = 1 then base else base ^ "-" ^ string_of_int n in
      if Hashtbl.mem used_ids id then fresh (n + 1) else (Hashtbl.add used_ids id (); id) in
    fresh 1 in
  let documentation = Option.map (fun documentation ->
      let rec begins_with_title = function
        | Cmarkit.Block.Heading (heading, _) -> Cmarkit.Block.Heading.level heading = 1
        | Cmarkit.Block.Blocks (first :: _, _) -> begins_with_title first
        | _ -> false in
      let parsed = Documentation.parse documentation in
      let title = begins_with_title (Cmarkit.Doc.block parsed) in
      let first = ref true in
      Documentation_html.render ~heading:(fun level text ->
          let page_title = !first && title in
          first := false;
          let level = if page_title then 1 else max 3 (level + 1) in
          let id = fresh_id text in
          if not page_title then article_outline := (level, id, text) :: !article_outline;
          min 6 level, id) linker parsed) introduction in
  add (Html.markup "<header class=\"theory library\">\n");
  let total = List.fold_left (fun total (theory : Entity_index.theory) -> total + theory.results) 0 theories in
  let count number one many = Printf.sprintf "%d %s" number (if number = 1 then one else many) in
  let totals = Html.(element "p" ~attributes:["class", "totals"]
                       (text (Printf.sprintf "%s · %s · " (count (List.length theories) "theory" "theories")
                                (count total "checked result" "checked results"))
                        ++ element "a" ~attributes:["href", Grades.path] (text "what the grades mean"))
                     ++ markup "\n") in
  (* The documentation's lede, before its first heading, introduces the
     page; the rest follows the results. *)
  let body = match documentation with
    | Some html when Html.find html "<h1" = Some 0 ->
        let title, rest = Html.cut html (String.length "</h1>" + Option.get (Html.find html "</h1>")) in
        add Html.(title ++ markup "\n");
        rest
    | Some html -> add (Html.markup "<h1>The Graded library</h1>\n"); html
    | None -> add (Html.markup "<h1>The Graded library</h1>\n"); Html.empty in
  add totals;
  let opening, rest = lede body in
  let doc html = Html.(element "div" ~attributes:["class", "doc"] html ++ markup "\n") in
  let blank html = String.trim (Html.to_string html) = "" in
  if not (blank opening) then add (doc opening);
  add (Html.markup "</header>\n");
  (* The notable results, as the catalogue lists them, the rest of the
     documentation, the lists declarations are tagged from and the
     subjects, each page of which lists a subject's theories. *)
  let overview, problems = overview index ~grades ~tags ~roots ~catalogue linker in
  if not (Html.is_empty overview.results) then begin
    add (heading "notable-results" "Notable results");
    add overview.results
  end;
  let about = not (blank rest) in
  if about then begin
    add (heading "about" "About the library");
    add (doc rest)
  end;
  if not (Html.is_empty overview.lists) then begin
    add (heading "lists" "Lists");
    add overview.lists
  end;
  add (heading "subjects" "Subjects");
  add overview.subjects;
  let outline = let open Html in
    markup "<ol>\n"
    ++ (if is_empty overview.results then empty else
          markup "<li class=\"level-2\"><a href=\"#notable-results\">Notable results</a></li>\n" ++ overview.outline)
    ++ (if not about then empty else markup "<li class=\"level-2\"><a href=\"#about\">About the library</a></li>\n")
    ++ concat (List.map (fun (level, id, title) ->
        element "li" ~attributes:["class", "level-" ^ string_of_int level]
          (element "a" ~attributes:["href", "#" ^ fragment id] (text title)) ++ markup "\n") (List.rev !article_outline))
    ++ (if is_empty overview.lists then empty else markup "<li class=\"level-2\"><a href=\"#lists\">Lists</a></li>\n")
    ++ markup "<li class=\"level-2\"><a href=\"#subjects\">Subjects</a></li>\n</ol>\n" in
  {Page_content.path = "index.html"; title = "The Graded library"; description = "";
   outline = Some outline; trail = []; theory = None; body_html = Html.contents buffer}, problems
