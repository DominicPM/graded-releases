[@@@warning "+4"]

(** Theory pages; see the interface. *)
open Graded

let source index (checked : Theory_document.Presentation.t) =
  let source = checked.document.source in
  let text = Graded_editor.Document_text.make source in
  let classified = Graded_editor.Source_features.classified
      ~classify:(Graded_editor.Queries.classify_presentation checked) text in
  let occurrences = List.concat_map (fun (result : Theory_document.Presentation.result) -> result.occurrences) checked.results in
  let imports = List.map (fun (import : Theory_syntax.import) ->
      {Source_html.start = import.site.start; stop = import.site.stop; expansion=None; entity = Documentation.theory_entity import.path})
      checked.document.imports in
  Source_html.prepare (Source.text source) classified
    (imports @ Source_html.occurrence_links
                 ~alias_expansion:(fun name arguments -> Option.map fst
                   (Graded_editor.Entity_signature.alias_expansion checked.theory name arguments)) ~type_entity:(Entity_index.type_entity index)
                 (Array.map fst classified) occurrences)

(* The breadcrumb through the directory theories above a theory. *)
let trail index theory ~current =
  let components = Theory_name.components theory in
  List.mapi (fun position component ->
      let prefix = List.filteri (fun i _ -> i <= position) components in
      let directory = Theory_name.make (prefix @ [component]) in
      let last = position = List.length components - 1 in
      if last && current then Html.element "span" ~attributes:["aria-current", "page"] (Html.text component)
      else
        let target = if last then Some (Entity_index.page theory) else Entity_index.href index (Documentation.theory_entity directory) in
        match target with
        | Some href -> Html.element "a" ~attributes:["href", href] (Html.text component)
        | None -> Html.element "span" (Html.text component)) components

let description documentation =
  let quiet : Documentation_html.linker = {href = (fun _ -> None); referenced = ignore; popups = false; deferred = false} in
  Option.fold ~none:"" ~some:(fun documentation -> Documentation_html.plain ~limit:160 (Documentation_html.summary quiet (Documentation.parse documentation)))
    documentation

let plural count noun = Printf.sprintf "%d %s%s" count noun (if count = 1 then "" else "s")

let content cards ~headers ?overview theory (checked : Theory_document.Presentation.t) prepared =
  let index = Entity_card.index cards in
  let text = Source.text checked.document.source in
  let length = String.length text in
  let registry = Tag_index.registry (Entity_card.tags cards) in
  let linker : Documentation_html.linker =
    {href = Entity_index.href index; referenced = Entity_card.cites cards; popups = true; deferred = true} in
  let buffer = Html.buffer (8 * length) in
  let add = Html.add buffer in
  let line_start offset = if offset <= 0 then 0 else
      match String.rindex_from_opt text (offset - 1) '\n' with Some newline -> newline + 1 | None -> 0 in
  let next_line offset = match String.index_from_opt text (min offset (length - 1)) '\n' with
    | Some newline when offset < length -> newline + 1 | _ -> length in
  let blank first last = first >= last || String.trim (String.sub text first (last - first)) = "" in
  (* Code is shown flat: the indentation of the command it belongs to is
     removed from each of its lines. It ends at its last character rather
     than with the blank lines after it. *)
  let column = ref 0 in
  (* Spaces after a newline are always text between tokens, never part of
     markup. *)
  let highlighted first last =
    Html.reindent ~column:!column ~at_line_start:(first = line_start first) (Source_html.render prepared linker first last) in
  let code ?(classes = "code") first last =
    let last = ref last in
    while !last > first && (text.[!last - 1] = ' ' || text.[!last - 1] = '\n' || text.[!last - 1] = '\r') do decr last done;
    if !last > first then
      add Html.(element "pre" ~attributes:["class", classes] (highlighted first !last) ++ markup "\n") in
  let headings = ref [] and used_ids = Hashtbl.create 32 in
  List.iter (fun id -> Hashtbl.add used_ids id ())
    Layout.reserved_ids;
  (* The theories it re-exports, which an umbrella gathers, unless an
     overview presents them instead. *)
  let gathered = if Option.is_some overview then []
    else List.filter (fun (import : Theory_syntax.import) -> import.public) checked.document.imports in
  if gathered <> [] then Hashtbl.add used_ids "theories" ();
  let fresh_id title =
    let base = Documentation_html.slug title in
    let rec fresh n = let id = if n = 1 then base else base ^ "-" ^ string_of_int n in
      if Hashtbl.mem used_ids id then fresh (n + 1)
      else (Hashtbl.add used_ids id (); id) in
    fresh 1 in
  (* Reserve formal section anchors before prose so existing links retain
     their destinations when an introduction happens to use the same title. *)
  if Option.is_some overview then List.iter (fun id -> Hashtbl.add used_ids id ()) ["notable-results"; "about"; "lists"; "subjects"];
  let section_ids = List.mapi (fun position (command : Theory_syntax.command) ->
      match[@warning "-4"] command.node with Heading (_, title) -> Some (position, fresh_id title) | _ -> None)
      checked.document.commands |> List.filter_map Fun.id in
  let section_level = ref 1 in
  let prose_html ?(base = !section_level) documentation =
    Documentation_html.render ~heading:(fun level title ->
        let level = min 6 (base + level) and id = fresh_id title in
        headings := `Heading (level, id, title) :: !headings;
        level, id) linker (Entity_card.parsed cards documentation) in
  let doc html = Html.(element "div" ~attributes:["class", "doc"] html ++ markup "\n") in
  let prose ?base documentation = add (doc (prose_html ?base documentation)) in
  (* Documentation as checking resolved it, found by where it begins; failing
     that, as written, with no references resolved. *)
  let documentation (result : Theory_document.Presentation.result) block first last =
    match List.find_opt (fun (_, documentation) ->
        let span = Documentation.span (Documentation.source documentation) in
        first <= span.start && span.start < last) result.documented with
    | Some (_, documentation) -> documentation
    | None -> fst (Documentation.analyse block ~resolve:(fun _ _ -> [])) in
  let tokens = Source_html.tokens prepared in
  let definitions = ref 0 and results = ref 0 in
  let reference entity text = Documentation_html.link linker entity (Html.text text) in
  (* The blocks open around the current command, innermost first: a locale's
     body or a reopened locale, or a scope that only qualifies names or
     activates notation. *)
  let blocks : Documentation.entity option list ref = ref [] in
  let locale_of (result : Theory_document.Presentation.result) name =
    match result.locales with
    | [entity] -> Some entity
    | _ -> Entity_index.entity Locale (Ident.to_string name) in
  add (Html.markup "<header class=\"theory\">\n<p class=\"eyebrow\">Theory</p>\n");
  add Html.(element "h1" (Layout.breakable (Theory_name.to_string theory)) ++ markup "\n");
  let meta = Html.length buffer in
  let introduction = Theory.documentation checked.theory (Documentation.theory_entity theory) in
  (match overview with
   | None ->
       Option.iter (fun documentation ->
           prose documentation;
           add (Tag_registry.badges registry (Documentation.tags documentation))) introduction;
       add (Html.markup "</header>\n")
   | Some overview ->
       (* A page with an overview leads with it: the documentation's lede,
          before its first heading, introduces the page, and the rest
          follows the overview under a heading of its own. *)
       let before = !headings in
       let html = Option.fold ~none:Html.empty ~some:(fun documentation -> prose_html ~base:2 documentation) introduction in
       let article = List.filteri (fun index _ -> index < List.length !headings - List.length before) !headings in
       headings := before;
       let opening, rest = Library_index.lede html in
       let blank html = String.trim (Html.to_string html) = "" in
       if not (blank opening) then add (doc opening);
       Option.iter (fun documentation -> add (Tag_registry.badges registry (Documentation.tags documentation))) introduction;
       add (Html.markup "</header>\n");
       let overview : Library_index.overview = overview linker in
       let section id title html =
         add Html.(element "h2" ~attributes:["id", id] (element "a" ~attributes:["href", "#" ^ fragment id] (text title))
                   ++ markup "\n" ++ html);
         headings := `Heading (2, id, title) :: !headings in
       if not (Html.is_empty overview.results) then begin
         section "notable-results" "Notable results" overview.results;
         headings := `Raw overview.outline :: !headings
       end;
       if not (blank rest) then begin
         section "about" "About the library" (doc rest);
         headings := article @ !headings
       end;
       if not (Html.is_empty overview.lists) then section "lists" "Lists" overview.lists;
       section "subjects" "Subjects" overview.subjects);
  let anchors position (result : Theory_document.Presentation.result) =
    let here entity = match Entity_index.command index entity with
      | Some (declaring, at) -> at = position && Theory_name.to_string declaring = Theory_name.to_string theory
      | None -> true in
    let declared = List.sort_uniq compare
        (List.filter here result.declared @ Entity_index.declared_at index theory position) in
    List.iter (fun entity -> add (Html.element "span" ~attributes:["class", "anchor"; "id", Entity_index.key entity] Html.empty))
      declared in
  (* The gathered theories, each with the summary sentence of its
     documentation. *)
  if gathered <> [] then begin
    add (Html.markup "<h2 id=\"theories\"><a href=\"#theories\">Theories</a></h2>\n<ul class=\"theories\">\n");
    List.iter (fun (import : Theory_syntax.import) ->
        let entity = Documentation.theory_entity import.path in
        let name = Html.text (Theory_name.to_string import.path) in
        let summary = match Entity_index.theory index import.path with
          | Some {summary; _} when not (Html.is_empty summary) -> Html.element "div" ~attributes:["class", "summary"] summary
          | Some _ | None -> Html.empty in
        add Html.(element "li" ((match Entity_index.href index entity with
            | Some href -> element "a" ~attributes:["href", href] name
            | None -> element "span" name) ++ summary) ++ markup "\n")) gathered;
    add (Html.markup "</ul>\n");
    headings := `Heading (2, "theories", "Theories") :: !headings
  end;
  List.iteri (fun position ((command : Theory_syntax.command), (result : Theory_document.Presentation.result)) ->
      let leading ?base () = Option.iter (fun block ->
          let span = Documentation.span block in
          prose ?base (documentation result block span.start span.stop)) command.documentation in
      (* Only a heading opens a section. *)
      match[@warning "-4"] command.node with
      | Heading (level, title) ->
          let id = List.assoc position section_ids in
          let level = match level with Section -> 2 | Subsection -> 3 | Subsubsection -> 4 in
          section_level := level;
          headings := `Heading (level, id, title) :: !headings;
          add Html.(element ("h" ^ string_of_int level) ~attributes:["id", id]
                      (element "a" ~attributes:["href", "#" ^ fragment id] (text title)) ++ markup "\n");
          leading ()
      | Scope Command.End -> (match !blocks with _ :: rest -> blocks := rest | [] -> ())
      | Scope (Command.Namespace _ | Command.Include_scope _) -> blocks := None :: !blocks
      | Context name ->
          (* A reopened locale is stated once, compactly, where its block
             begins; each result inside names it. *)
          let locale = locale_of result name in
          blocks := locale :: !blocks;
          Option.iter (fun (locale : Documentation.entity) ->
              let header = headers locale in
              add Html.(element "aside" ~attributes:["class", "context"]
                          (element "div" ~attributes:["class", "label"] (text "In the locale " ++ reference locale (Ident.basename locale.name))
                           ++ Option.fold ~none:empty ~some:(element "pre" ~attributes:["class", "code"]) header)
                        ++ markup "\n")) locale
      | node when not (Entity_index.shown node) -> anchors position result
      | node ->
          let start = command.range.start and stop = command.range.stop in
          column := start - line_start start;
          let role = match node with
            | Lemma lemma -> Some (Theory_syntax.role_name lemma.role)
            | _ -> None in
          let classes = match node, role with
            | _, Some role -> "decl statement role-" ^ role
            | Locale _, None -> "decl locale"
            | (Declaration _ | Recursive_function _ | Specification _ | Quotient _), None -> "decl definition"
            | _ -> "decl" in
          (match Entity_index.role node with
           | Some Result -> incr results
           | Some Definition -> incr definitions
           | None -> ());
          (* The kind is the result's role or the command's keyword. *)
          let kind = match role with
            | Some role -> role
            | None ->
                let first = Source_html.first_token prepared start in
                if first < Array.length tokens then Lexer.spelling tokens.(first) else "" in
          let primary = Entity_index.primary command result.declared in
          let name = Option.map (fun (entity : Documentation.entity) -> Ident.basename entity.name) primary in
          add Html.(markup "<article class=\"" ++ attribute classes ++ markup "\""
                    ++ Option.fold ~none:empty ~some:(fun name -> markup " aria-label=\"" ++ attribute (kind ^ " " ^ name) ++ markup "\"") name
                    ++ markup ">\n");
          anchors position result;
          Option.iter (fun (entity : Documentation.entity) ->
              headings := `Declaration (classes, Entity_index.key entity, Ident.basename entity.name) :: !headings) primary;
          let context = match List.find_map Fun.id !blocks with
            | Some (locale : Documentation.entity) ->
                [Html.(element "span" ~attributes:["class", "chip context"] (text "in " ++ reference locale (Ident.basename locale.name)))]
            | None -> [] in
          let grade = Option.fold ~none:[] ~some:(fun theorem ->
              (* A definition's grade is shown only where it is not the
                 default. *)
              let grade = Kernel.grade theorem in
              if role = None && World.equal grade World.intuitionistic then [] else [Grades.badge grade]) result.theorem in
          let badges = match command.documentation with
            | Some block ->
                let span = Documentation.span block in
                Tag_registry.badges registry (Documentation.tags (documentation result block span.start span.stop))
            | None -> Html.empty in
          (* The elaborated statement and the users of the declaration open
             inside its source panel, from toggles in its head. *)
          let elaboration = match primary with
            | Some ({kind = Fact; _} as entity) -> Entity_card.statement cards entity
            | _ -> None in
          let key = Option.map Entity_index.key primary in
          let toggle prefix label = match key with
            | Some key -> Html.element "button" ~attributes:["class", "toggle"; "type", "button"; "aria-expanded", "false";
                                                       "aria-controls", prefix ^ key] (Html.text label)
            | None -> Html.empty in
          let actions = match primary, name with
            | Some entity, Some name ->
                let key = Entity_index.key entity in
                let line = Entity_index.source_line command in
                (if elaboration = None then [] else [toggle "elaborated:" "Elaborated"])
                @ [Cross_reference.toggle position]
                @ [Html.element "button" ~attributes:["class", "copy-link"; "type", "button";
                                                      "data-href", Entity_index.page theory ^ "#" ^ Html.fragment key;
                                                      "title", "Copy a link to this declaration"; "aria-label", "Copy a link to " ^ name]
                     (Html.markup "<span aria-hidden=\"true\"></span>");
                   Html.element "a" ~attributes:["class", "source-link"; "href", Printf.sprintf "%s#L%d" (Entity_index.source_page theory) line;
                                                 "title", Printf.sprintf "Source, line %d" line;
                                                 "aria-label", Printf.sprintf "Source of %s, line %d" name line] (Html.text "Source")]
            | _ -> [] in
          (* The kind and name head the declaration, one level below the
             section it is in, and its documentation's headings are below
             that. *)
          let level = min 6 (!section_level + 1) in
          add Html.(element "div" ~attributes:["class", "decl-head"]
                      (element "span" ~attributes:["class", "title"; "role", "heading"; "aria-level", string_of_int level]
                         (element "span" ~attributes:["class", "kind"] (text kind)
                          ++ (match primary, name with
                              | Some entity, Some name ->
                                  element "a" ~attributes:["class", "name"; "href", "#" ^ fragment (Entity_index.key entity)] (text name)
                              | _ -> empty))
                       ++ concat (context @ grade) ++ badges
                       ++ element "span" ~attributes:["class", "actions"] (concat actions))
                    ++ markup "\n");
          leading ~base:level ();
          (* Member documentation and proofs interrupt the code; everything
             else is code, kept as written. *)
          let members = ref [] and run = ref [] in
          let close_run () = (match !run with
              | [] -> ()
              | last :: _ as reversed ->
                  let first = List.hd (List.rev reversed) in
                  members := (`Member (List.rev reversed), line_start first.Lexer.range.start, next_line (last.Lexer.range.stop - 1)) :: !members);
            run := [] in
          let next = ref (Source_html.first_token prepared start) in
          while !next < Array.length tokens && tokens.(!next).range.stop <= stop do
            let token = tokens.(!next) in
            (match token.kind with
             | Documentation _ -> run := token :: !run
             | _ -> close_run ());
            incr next
          done;
          close_run ();
          let proofs = List.filter_map (fun (proof : Proof_text.t) ->
              let first = line_start proof.range.start in
              if not (blank first proof.range.start) then None
              else if not (String.contains (String.sub text proof.range.start (proof.range.stop - proof.range.start)) '\n')
              then Some (`Line, first, proof.range.stop)
              else Some (`Proof, first, proof.range.stop)) (Theory_syntax.proofs command) in
          let cuts = List.sort (fun (_, a, _) (_, b, _) -> compare a b) (!members @ proofs) in
          add (Html.markup "<div class=\"source\">\n");
          (match elaboration, key with
           | Some statement, Some key ->
               add Html.(markup "<div class=\"expander elaboration\" id=\"" ++ attribute ("elaborated:" ^ key) ++ markup "\" hidden>"
                         ++ markup "<div class=\"label\">Elaborated statement</div>"
                         ++ element "pre" ~attributes:["class", "sig"] statement ++ markup "</div>\n")
           | _ -> ());
          let cursor = List.fold_left (fun cursor (piece, first, last) ->
              if first > cursor then code cursor first;
              (match piece with
               | `Member run ->
                   let block = Documentation.block run in
                   let documentation = documentation result block first last in
                   add Html.(element "div" ~attributes:["class", "doc member"]
                               (prose_html ~base:level documentation
                                ++ Tag_registry.badges registry (Documentation.tags documentation))
                             ++ markup "\n")
               | `Line -> code ~classes:"code by" first last
               | `Proof ->
                   let second = next_line first in
                   let lines = List.length (String.split_on_char '\n' (String.trim (String.sub text first (last - first)))) in
                   add Html.(markup "<details class=\"proof\">"
                             ++ element "summary" (element "code" ~attributes:["class", "code"] (highlighted first (max first (second - 1)))
                                                   ++ element "span" ~attributes:["class", "lines"] (text (Printf.sprintf "%d lines" lines)))
                             ++ markup "\n");
                   code second last;
                   add (Html.markup "</details>\n"));
              max cursor last) start cuts in
          code cursor stop;
          if Option.is_some key then add (Cross_reference.listing position);
          add (Html.markup "</div>\n</article>\n");
          column := 0;
          match node with
          | Locale {opening = true; _} ->
              blocks := List.find_opt (fun (entity : Documentation.entity) -> entity.kind = Locale) result.declared :: !blocks
          | _ -> ()) (Entity_index.commands theory checked);
  (* The outline: the headings, and under them each declaration. *)
  let outline = match List.rev !headings with
    | [] -> None
    | entries -> Some Html.(markup "<ol>\n" ++ concat (List.map (function
        | `Raw html -> html
        | `Heading (level, id, title) ->
            element "li" ~attributes:["class", "level-" ^ string_of_int level]
              (element "a" ~attributes:["href", "#" ^ fragment id] (text title)) ++ markup "\n"
        | `Declaration (classes, key, name) ->
            element "li" ~attributes:["class", "entry " ^ classes]
              (element "a" ~attributes:["href", "#" ^ fragment key] (text name)) ++ markup "\n")
        entries) ++ markup "</ol>\n") in
  (* What the page holds, and its source, below the title. *)
  let summary = Html.(element "p" ~attributes:["class", "meta"]
                        (text (String.concat "" (List.map (fun item -> item ^ " · ")
                                                   ((if !definitions = 0 then [] else [plural !definitions "definition"])
                                                    @ (if !results = 0 then [] else [plural !results "result"]))))
                         ++ element "a" ~attributes:["href", Entity_index.source_page theory] (text "source"))
                      ++ markup "\n") in
  (* The page is copied out of its buffer once, with the summary in place:
     pages are large, and each copy of one is garbage the size of the page. *)
  let main = Html.contents_inserting buffer meta summary in
  {Page_content.path = Entity_index.page theory; title = Theory_name.to_string theory;
   description = description introduction; outline; trail = trail index theory ~current:true;
   theory = Some (Theory_name.to_string theory); body_html = main}
