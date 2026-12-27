(** Documentation blocks: dedenting, source extents and resolved references. *)
open Graded
open Check

let source text = Source.make ~uri:"file:///Doc.grd" ~version:1 text

(* Every line of [text] that starts with [///] after indentation becomes a
   documentation token, as the theory lexer produces them. *)
let block text =
  let document = source text in
  let lines = String.split_on_char '\n' text in
  let _, tokens = List.fold_left (fun (offset, tokens) line ->
      let next = offset + String.length line + 1 in
      match String.index_opt line '/' with
      | Some first when String.length line >= first + 3 && String.sub line first 3 = "///" ->
          let stop = offset + String.length line in
          next, {Lexer.kind = Documentation (Source.range document (offset + first + 3) stop);
                 range = Source.range document (offset + first) stop} :: tokens
      | _ -> next, tokens) (0, []) lines in
  Documentation.block (List.rev tokens)

let entity kind name = {Documentation.kind; name = Ident.of_string name}

let () =
  run "one conventional space and the common indentation are removed" (fun () ->
      let doc = block "/// Summary line.\n///\n///   indented\n/// back" in
      check_eq "text" ~show:Fun.id "Summary line.\n\n  indented\nback" (Documentation.text doc);
      let doc = block "///     A code block\n///     continues\n///\n///       deeper" in
      check_eq "shared indentation" ~show:Fun.id "A code block\ncontinues\n\n  deeper" (Documentation.text doc);
      let doc = block "///\tTabbed\n///\t\tmore" in
      check_eq "tabs compare byte for byte" ~show:Fun.id "Tabbed\n\tmore" (Documentation.text doc);
      check "span covers the markers"
        (Source.slice (Documentation.span doc) = "///\tTabbed\n///\t\tmore"));

  run "text offsets map back to the source line they came from" (fun () ->
      let doc = block "  /// First line.\n  /// See `x` here." in
      let text = Documentation.text doc in
      let first = String.index text '`' in
      let range = Documentation.source_range doc first (first + 3) in
      check_eq "second line" ~show:Fun.id "`x`" (Source.slice range);
      check "line" ((Source.position range.source range.start).line = 1);
      let blank = block "/// x\n///\n/// y" in
      let point offset = (Documentation.source_range blank offset offset).start in
      check "newlines and blank lines map to their own source extents"
        (point 1 = 5 && point 2 = 9 && point 3 = 14);
      check "outlying offsets clamp to the first and last lines"
        (point (-1) = 4 && point 100 = 15));

  run "source ranges stay accurate across a long documentation block" (fun () ->
      let count = 20000 in
      let text = String.concat "\n" (List.init count (fun _ -> "/// x")) in
      let doc = block text in
      let correct = ref true in
      for line = 0 to count - 1 do
        let range = Documentation.source_range doc (2 * line) (2 * line + 1) in
        if range.start <> 6 * line + 4 || Source.slice range <> "x" then correct := false
      done;
      check "each text line maps to its source extent" !correct);

  let scope = [entity Constant "append"; entity Fact "append.simps"; entity Constant "list"; entity Type "list";
               entity Notation "concatenation"] in
  let resolve kind name = List.filter (fun (candidate : Documentation.entity) ->
      Ident.to_string candidate.name = Ident.to_string name
      && Option.fold ~none:true ~some:(fun kind -> kind = candidate.kind) kind) scope in

  run "code-span labels resolve to declarations" (fun () ->
      let doc, diagnostics = Documentation.analyse ~resolve
          (block "/// Joins by [`append`]; see [its laws][`append.simps`] and [`type@list`].") in
      check "no warnings" (diagnostics = []);
      let references = Documentation.references doc in
      check_eq "references" ~show:(String.concat ", ")
        ["append"; "append.simps"; "list"]
        (List.map (fun (reference : Documentation.reference) -> reference.written) references);
      check "targets" (List.map (fun (reference : Documentation.reference) -> reference.target) references
                       = [Some (entity Constant "append"); Some (entity Fact "append.simps"); Some (entity Type "list")]);
      check_eq "label extent" ~show:Fun.id "`append`" (Source.slice (List.hd references).label));

  run "code, ordinary links and maths are not references" (fun () ->
      let doc, diagnostics = Documentation.analyse ~resolve
          (block "/// `[`append`]` and [site](https://example.org) and $[x]$\n///\n///     [`append`]") in
      check "no warnings" (diagnostics = []);
      check "no references" (Documentation.references doc = []));

  run "unresolved and ambiguous references warn at their label" (fun () ->
      let doc, diagnostics = Documentation.analyse ~resolve
          (block "/// Unknown\n/// [`missing`] and [`list`] and [`Append`].") in
      check_eq "codes" ~show:(String.concat ", ")
        ["documentation.link"; "documentation.ambiguous"; "documentation.link"]
        (List.map (fun (diagnostic : Diagnostic.t) -> (Diagnostic.code_name diagnostic.code)) diagnostics);
      check "warnings" (List.for_all (fun (diagnostic : Diagnostic.t) -> diagnostic.severity = Warning) diagnostics);
      check_eq "second-line range" ~show:Fun.id "`missing`" (Source.slice (List.hd diagnostics).primary);
      check_eq "ambiguity names both" ~show:Fun.id
        "list names the constant list and the type list; write constant@list or type@list to choose one."
        (List.nth diagnostics 1).message;
      check "untargeted" (List.for_all (fun (reference : Documentation.reference) -> reference.target = None)
                            (Documentation.references doc));
      let candidates = [entity Constant "list"; entity Type "list"; entity Fact "list"] in
      let _, diagnostics = Documentation.analyse ~resolve:(fun _ _ -> candidates) (block "/// [`list`]") in
      check "three alternatives retain their punctuation"
        (match diagnostics with
         | [diagnostic] -> diagnostic.Diagnostic.message =
             "list names the constant list, the type list and the fact list; write constant@list, type@list or fact@list to choose one."
         | _ -> false));

  run "a prefix naming no kind is reported as one, even before a resolvable name" (fun () ->
      let doc, diagnostics = Documentation.analyse ~resolve (block "/// By [`theorem@append`] and [`@append`].") in
      check_eq "both labels warn" ~show:(String.concat " | ")
        ["theorem is not a kind of declaration; write theory@, constant@, type@, class@, fact@, notation@, bundle@, \
          locale@, interpretation@, module@, method@, mapping@, derivation@, registration@, reflection@ or ruleset@.";
         "An empty word is not a kind of declaration; write theory@, constant@, type@, class@, fact@, notation@, bundle@, \
          locale@, interpretation@, module@, method@, mapping@, derivation@, registration@, reflection@ or ruleset@."]
        (List.map (fun (diagnostic : Diagnostic.t) -> diagnostic.message) diagnostics);
      check "each is a link warning at its label"
        (List.map (fun (diagnostic : Diagnostic.t) -> diagnostic.code, Source.slice diagnostic.primary) diagnostics
         = [Diagnostic.Documentation_link, "`theorem@append`"; Diagnostic.Documentation_link, "`@append`"]);
      check "neither has a target"
        (List.for_all (fun (reference : Documentation.reference) -> reference.target = None) (Documentation.references doc)));

  run "a declaration reference written as a link's address warns there" (fun () ->
      let doc, diagnostics = Documentation.analyse ~resolve
          (block "/// See [the laws](fact@append.simps) and [site](https://example.org/a@b).") in
      check_eq "one link warning at the address" ~show:(String.concat " | ")
        ["documentation.link fact@append.simps"]
        (List.map (fun (diagnostic : Diagnostic.t) ->
             Diagnostic.code_name diagnostic.code ^ " " ^ Source.slice diagnostic.primary) diagnostics);
      check "it suggests the reference form"
        (List.for_all (fun (diagnostic : Diagnostic.t) -> contains diagnostic.message "[the laws][`fact@append.simps`]")
           diagnostics);
      check "no reference is recorded" (Documentation.references doc = []));

  run "many ambiguous documentation targets stay bounded" (fun () ->
      let count = 3000 in
      let candidates = List.init count (fun index -> entity Constant (Printf.sprintf "Namespace%d.shared" index)) in
      let block = block "/// See [`shared`]." in
      let before = Gc.allocated_bytes () in
      let _, diagnostics = Documentation.analyse ~resolve:(fun _ _ -> candidates) block in
      let allocated = Gc.allocated_bytes () -. before in
      check "ambiguity is reported at the link"
        (match diagnostics with
         | [diagnostic] -> diagnostic.Diagnostic.code = Diagnostic.Documentation_ambiguous
             && Source.slice diagnostic.primary = "`shared`"
         | _ -> false);
      check "formatting many candidates uses bounded allocation" (allocated < 80_000_000.));

  run "a parsed document carries each reference on its link" (fun () ->
      let doc, _ = Documentation.analyse ~resolve (block "/// See [`append`] and $x^2$.") in
      let found = ref [] in
      let inline _ () = function
        | Cmarkit.Inline.Link (link, _) ->
            (match Cmarkit.Inline.Link.reference link with
             | `Ref (_, _, label) ->
                 Option.iter (fun (reference : Documentation.reference) -> found := reference.written :: !found)
                   (Cmarkit.Meta.find Documentation.reference_key (Cmarkit.Label.meta label))
             | `Inline _ -> ());
            Cmarkit.Folder.default
        | _ -> Cmarkit.Folder.default in
      let folder = Cmarkit.Folder.make ~inline () in
      Cmarkit.Folder.fold_doc folder () (Documentation.parse doc);
      check_eq "link references" ~show:(String.concat ", ") ["append"] !found);

  run "many links retain their individual resolved targets" (fun () ->
      let count = 8000 in
      let text = "/// " ^ String.concat " " (List.init count (fun index ->
          if index mod 2 = 0 then "[`constant@append`]" else "[`type@list`]")) in
      let doc, diagnostics = Documentation.analyse ~resolve (block text) in
      let found = ref 0 and correct = ref true in
      let inline _ () = function
        | Cmarkit.Inline.Link (link, _) ->
            (match Cmarkit.Inline.Link.reference link with
             | `Ref (_, _, label) ->
                 (match Cmarkit.Meta.find Documentation.reference_key (Cmarkit.Label.meta label) with
                  | Some (reference : Documentation.reference) ->
                      let expected = if !found mod 2 = 0 then entity Constant "append" else entity Type "list" in
                      if reference.target <> Some expected then correct := false;
                      incr found
                  | None -> correct := false)
             | `Inline _ -> correct := false);
            Cmarkit.Folder.default
        | _ -> Cmarkit.Folder.default in
      Cmarkit.Folder.fold_doc (Cmarkit.Folder.make ~inline ()) () (Documentation.parse doc);
      check "every parsed link has the matching resolved target"
        (diagnostics = [] && !correct && !found = count));

  run "relocation moves every range and keeps equality meaningful" (fun () ->
      let doc, _ = Documentation.analyse ~resolve (block "/// See [`append`].\nlemma") in
      check "equal to itself" (Documentation.equal doc doc);
      let shifted = Documentation.map_ranges (fun range ->
          Source.range range.source (range.start + 1) (range.stop + 1)) doc in
      check "moved" (not (Documentation.equal doc shifted));
      check "label moved" ((List.hd (Documentation.references shifted)).label.start
                           = (List.hd (Documentation.references doc)).label.start + 1));

  let tag_codes text =
    let doc, diagnostics = Documentation.analyse ~resolve (block text) in
    doc, List.map (fun (diagnostic : Diagnostic.t) -> (Diagnostic.code_name diagnostic.code)) diagnostics in

  run "malformed and repeated tags warn at the word" (fun () ->
      let doc, diagnostics = Documentation.analyse ~resolve
          (block "/// Summary.\n///\n/// #1000theorems:Q1 #Bad_Set #100theorems: #1000theorems:Q1") in
      check_eq "codes" ~show:(String.concat ", ")
        ["documentation.tag"; "documentation.tag"; "documentation.tag"]
        (List.map (fun (diagnostic : Diagnostic.t) -> (Diagnostic.code_name diagnostic.code)) diagnostics);
      check_eq "malformed word" ~show:Fun.id "#Bad_Set" (Source.slice (List.hd diagnostics).primary);
      check_eq "repeat" ~show:Fun.id "#1000theorems:Q1" (Source.slice (List.nth diagnostics 2).primary);
      check_eq "only the first survives" ~show:(String.concat ", ") ["1000theorems:Q1"]
        (List.map Documentation.tag_to_string (Documentation.tags doc)));

  run "many tags retain their order and detect repeats across paragraphs" (fun () ->
      let count = 12000 in
      let words = List.init count (fun index -> "#set:" ^ string_of_int index) in
      let text = "/// " ^ String.concat " " words ^ "\n///\n/// #set:5 #set" in
      let doc, diagnostics = Documentation.analyse ~resolve (block text) in
      let tags = List.map Documentation.tag_to_string (Documentation.tags doc) in
      check "all distinct tags retain source order" (tags = List.map (fun word -> String.sub word 1 (String.length word - 1)) words @ ["set"]);
      check "the repeated key is diagnosed at its second occurrence"
        (match diagnostics with
         | [diagnostic] -> diagnostic.Diagnostic.code = Diagnostic.Documentation_tag && Source.slice diagnostic.primary = "#set:5"
         | _ -> false));

  run "tags in code, fences, prose, headings and quotes are text" (fun () ->
      List.iter (fun text ->
          let doc, codes = tag_codes text in
          check ("no tags in " ^ String.escaped text) (Documentation.tags doc = []);
          check ("no warnings in " ^ String.escaped text) (codes = []))
        ["/// Uses `#1000theorems:Q1` here.";
         "/// Text\n/// ```\n/// #1000theorems:Q1\n/// ```";
         "/// See #1000theorems:Q1 for more.";
         "/// A\n/// #1000theorems:Q1 continues the paragraph.";
         "/// ## Landmarks";
         "/// > #1000theorems:Q1"]);

  run "TeX outside mathematics warns where it is written" (fun () ->
      let _, diagnostics = Documentation.analyse ~resolve
          (block "/// Let \\(\\beta\\) be \\alpha, with $x$ and \\$5.\n///\n/// \\[ y\n/// \\gamma \\]\n///\n/// \\begin{tikzpicture} \\draw x;\n/// \\end{tikzpicture}\n///\n/// So $a\n/// + b$ holds.") in
      check_eq "codes" ~show:(String.concat ", ") (List.init 6 (fun _ -> "documentation.tex"))
        (List.map (fun (diagnostic : Diagnostic.t) -> (Diagnostic.code_name diagnostic.code)) diagnostics);
      check_eq "where" ~show:(String.concat ", ") ["\\("; "\\alpha"; "\\["; "\\begin{tikzpicture}"; "$"; "$"]
        (List.map (fun (diagnostic : Diagnostic.t) -> Source.slice diagnostic.primary) diagnostics));
  run "a split display formula warns once at each of its halves" (fun () ->
      let _, diagnostics = Documentation.analyse ~resolve (block "/// $$a\n/// - b \\alpha$$") in
      check_eq "where" ~show:(String.concat ", ") ["$$"; "\\alpha"; "$$"]
        (List.map (fun (diagnostic : Diagnostic.t) -> Source.slice diagnostic.primary) diagnostics));
  run "TeX in mathematics, code and fences is not prose" (fun () ->
      List.iter (fun text ->
          let _, codes = tag_codes text in
          check ("no warnings in " ^ String.escaped text) (codes = []))
        ["/// With $\\alpha$ and $$\\beta$$, and \\$ alone.";
         "/// Uses `\\alpha` and `$`.";
         "/// ```tikz Caption.\n/// \\begin{tikzpicture}\\end{tikzpicture}\n/// ```"]);

  run "a tag paragraph is absent from the parsed document" (fun () ->
      let doc, _ = Documentation.analyse ~resolve (block "/// Summary.\n///\n/// #1000theorems:Q1") in
      let paragraphs = ref 0 in
      let block _ () = function
        | Cmarkit.Block.Paragraph _ -> incr paragraphs; Cmarkit.Folder.default
        | _ -> Cmarkit.Folder.default in
      Cmarkit.Folder.fold_doc (Cmarkit.Folder.make ~block ()) () (Documentation.parse doc);
      check_eq "paragraphs" ~show:string_of_int 1 !paragraphs;
      check "text keeps the source" (String.ends_with ~suffix:"#1000theorems:Q1" (Documentation.text (Documentation.source doc))));

  let valid language text = match Diagram.validate language text with
    | Ok () -> true
    | Error message -> prerr_endline message; false in
  let invalid language text expected = match Diagram.validate language text with
    | Ok () -> check ("rejected: " ^ text) false
    | Error message -> check_eq ("message for " ^ text) ~show:Fun.id expected message in

  run "fenced diagrams are recognised by their info string" (fun () ->
      check "tikz with a caption" (Diagram.of_info_string "tikz The nine-point circle"
                                   = Some (Diagram.Tikz, "The nine-point circle"));
      check "mermaid" (Diagram.of_info_string "mermaid" = Some (Diagram.Mermaid, ""));
      check "other languages are code" (Diagram.of_info_string "text" = None && Diagram.of_info_string "tikzcd" = None));


  run "malformed TikZ is rejected with the first problem" (fun () ->
      invalid Tikz "\\draw (0,0) -- (1,1);" "Only \\usetikzlibrary lines may precede the picture, not \\draw.";
      invalid Tikz "" "A tikz diagram must be a tikzpicture or tikzcd environment.";
      invalid Tikz "\\begin{tikzpicture}\\draw (0,0) node {a;\\end{tikzpicture}" "A { is never closed.";
      invalid Tikz "\\begin{tikzpicture}}\\end{tikzpicture}" "A } closes no {.";
      invalid Tikz "\\begin{tikzpicture}\\begin{scope}\\end{tikzpicture}" "\\end{tikzpicture} ends \\begin{scope}.";
      invalid Tikz "\\begin{tikzpicture}" "\\begin{tikzpicture} is never ended.";
      invalid Tikz "\\begin{figure}\\end{figure}" "A tikz diagram must be a tikzpicture or tikzcd environment, not figure.";
      invalid Tikz "\\begin{tikzpicture}\\end{tikzpicture}\n\\begin{tikzpicture}\\end{tikzpicture}"
        "A tikz diagram is a single picture; write a second block for another.";
      invalid Tikz "\\begin{tikzpicture}\\end{tikzpicture} after" "Nothing may follow the picture.";
      invalid Tikz "\\begin{tikzpicture}\\input{secrets}\\end{tikzpicture}" "\\input is not allowed in a diagram.";
      invalid Tikz "\\usepackage{x}\\begin{tikzpicture}\\end{tikzpicture}" "\\usepackage is not allowed in a diagram.";
      let picture body = "\\begin{tikzpicture}" ^ body ^ "\\end{tikzpicture}" in
      invalid Tikz (picture "\\node {\\inp^^75t{secrets}};")
        "^^ is not allowed in a diagram: write the character itself.";
      invalid Tikz (picture "\\includegraphics{secrets}") "\\includegraphics is not allowed in a diagram.";
      invalid Tikz (picture "\\pgfimage{secrets}") "\\pgfimage is not allowed in a diagram.";
      invalid Tikz (picture "\\pgfplotxyfile{secrets}") "\\pgfplotxyfile is not allowed in a diagram.";
      invalid Tikz (picture "\\pdffiledump{secrets}") "\\pdffiledump is not allowed in a diagram.";
      invalid Tikz (picture "\\IfFileExists{secrets}{}{}") "\\IfFileExists is not allowed in a diagram.";
      invalid Tikz (picture "\\makeatletter") "\\makeatletter is not allowed in a diagram.";
      invalid Tikz (picture "\\@input{secrets}") "\\@input is not allowed in a diagram.";
      invalid Tikz (picture "\\UseName{input}{secrets}") "\\UseName is not allowed in a diagram.";
      invalid Tikz (picture "\\begin{filecontents}{x}\\end{filecontents}")
        "The environment filecontents is not allowed in a diagram.";
      List.iter (fun operand -> invalid Tikz (picture ("\\draw plot" ^ operand ^ ";"))
                    "TikZ's plot file is not allowed in a diagram: write the coordinates in the picture.")
        [" file{secrets}"; "[mark=x] file {secrets}"; " file\n  {secrets}"];
      check "words merely containing the forbidden ones are pictures"
        (valid Tikz (picture "\\filldraw (0,0) circle (1) node {a profile{b}, $x^2$ file};"));
      invalid Tikz "\\begin{document}\\end{document}"
        "A tikz diagram is a picture, not a document: the site supplies the preamble.";
      invalid Tikz "\\begin{tikzpicture}\\end tikzpicture" "\\end must be followed by an environment name in braces.");

  run "Mermaid diagrams must name their kind and balance their nodes" (fun () ->
      check "a graph" (valid Mermaid "%% Bridges\ngraph LR\n  A((North)) -- a --- B[\"Island (Kneiphof)\"]\n  B --> C{Choice}\n  C --> D>flag]");
      check "front matter" (valid Mermaid "---\ntitle: Steps\n---\nsequenceDiagram\n  A->>B: hello (there");
      check "a pie needs no body" (valid Mermaid "pie");
      invalid Mermaid "" "A mermaid diagram cannot be empty.";
      invalid Mermaid "graf LR\n a --> b"
        "A mermaid diagram begins with its kind, such as graph, flowchart or sequenceDiagram, not graf.";
      invalid Mermaid "graph XY\n a --> b" "A graph's direction is one of TB, TD, BT, RL or LR, not XY.";
      invalid Mermaid "flowchart TD" "A mermaid flowchart needs at least one node or edge.";
      invalid Mermaid "graph TD\n a[open --> b" "A [ is never closed.";
      invalid Mermaid "graph TD\n a(open] --> b" "A ] closes a (.";
      invalid Mermaid "graph TD\n a --> b)" "A ) closes nothing.";
      invalid Mermaid "graph TD\n a[\"open] --> b" "A quoted label is never closed.";
      invalid Mermaid "---\ntitle: x\ngraph TD" "The diagram's front matter is never closed by ---.";
      invalid Mermaid "sequenceDiagram" "A mermaid sequenceDiagram needs content after its header.");

  run "documentation reports each malformed diagram at its block" (fun () ->
      let doc = block "/// Text.\n///\n/// ```tikz Caption\n/// \\draw (0,0);\n/// ```\n///\n/// ```mermaid Connected states\n/// graph LR\n/// a --> b\n/// ```\n///\n/// ```mermaid\n/// nothing\n/// ```\n///\n/// ```text\n/// \\draw\n/// ```" in
      let errors = Documentation.diagram_errors doc in
      check_eq "two errors" ~show:string_of_int 2 (List.length errors);
      check "errors" (List.for_all (fun (diagnostic : Diagnostic.t) ->
          diagnostic.severity = Error && (Diagnostic.code_name diagnostic.code) = "documentation.diagram") errors);
      check_eq "first range" ~show:Fun.id "```tikz Caption\n/// \\draw (0,0);\n/// ```" (Source.slice (List.hd errors).primary);
      check_eq "message" ~show:Fun.id
        "This mermaid diagram is malformed: A mermaid diagram begins with its kind, such as graph, flowchart or sequenceDiagram, not nothing."
        (List.nth errors 1).message);

  run "documentation diagrams require descriptive captions" (fun () ->
      let doc = block "/// ```tikz\n/// \\begin{tikzpicture}\\draw (0,0) -- (1,0);\\end{tikzpicture}\n/// ```" in
      match Documentation.diagram_errors doc with
      | [diagnostic] ->
          check_eq "code" ~show:Fun.id "documentation.diagram" (Diagnostic.code_name diagnostic.code);
          check_eq "message" ~show:Fun.id
            "This tikz diagram needs a concise caption describing the mathematical point of the figure."
            diagnostic.message
      | _ -> check "one caption error" false);

  run "a hover names a diagram it cannot draw" (fun () ->
      let doc, _ = Documentation.analyse ~resolve
          (block "/// Flipping.\n///\n/// ```mermaid The two states\n/// graph LR\n///   Off --> On\n/// ```\n///\n/// ```tikz\n/// \\begin{tikzpicture}\\end{tikzpicture}\n/// ```") in
      let hover = Graded_editor.Hover_markdown.render doc in
      check_eq "hover" ~show:Fun.id
        "Flipping.\n\n*Figure: The two states, drawn on the documentation site.*\n\n*A TikZ figure, drawn on the documentation site.*"
        hover);

  run "interactive references are typed and source-positioned without reading files" (fun () ->
      let doc = block "/// ```interactive Moving points\n/// assets/diagrams/geometry/example.js\n/// ```" in
      check "accepted" (Documentation.diagram_errors doc = []);
      (match Documentation.external_figures doc with
       | [reference] ->
           check_eq "asset" ~show:Fun.id "assets/diagrams/geometry/example.js" reference.path;
           check "range covers fence" (String.starts_with ~prefix:"```interactive" (Source.slice reference.range))
       | _ -> check "one external reference" false);
      List.iter (fun path -> check ("reject " ^ path) (Result.is_error (Diagram.asset_path path)))
        ["/tmp/test.js"; "https://example.org/test.js"; "assets/diagrams/../test.js";
         "assets/diagrams/%2e%2e/test.js"; "assets/diagrams/a.js\nassets/diagrams/b.js";
         "assets/diagrams/.js"; "assets/diagrams/a\\b.js"; "assets/diagrams/a.svg"];
      check "caption required" (Documentation.diagram_errors (block "/// ```interactive\n/// assets/diagrams/a.js\n/// ```") <> []);
      let documentation, _ = Documentation.analyse ~resolve doc in
      check "hover is descriptive" (Graded.Text.find (Graded_editor.Hover_markdown.render documentation) "Moving points" <> None);
      check "hover contains no script reference" (Graded.Text.find (Graded_editor.Hover_markdown.render documentation) ".js" = None));

  run "entities are ordered by kind, then by the name as written" (fun () ->
      (* A prime sorts before the dot that ends a component, and a digit,
         letter or subscript after it, so comparing component by component
         would order some of these pairs the other way. *)
      let names = ["a"; "a'"; "a.b"; "a_b"; "a.b.c"; "a.b'"; "a0"; "ab"; "a.B"; "A.a"; "a₁"; "a₁.b"; "b"; "a'.b"; "a.a'"] in
      let kinds = Documentation.[Theory; Constant; Fact; Rule_set] in
      let entities = List.concat_map (fun kind -> List.map (entity kind) names) kinds in
      let sign order = Int.compare order 0 in
      List.iter (fun (left : Documentation.entity) ->
          List.iter (fun (right : Documentation.entity) ->
              let expected = match compare left.kind right.kind with
                | 0 -> String.compare (Ident.to_string left.name) (Ident.to_string right.name)
                | order -> order in
              check_eq (Ident.to_string left.name ^ " against " ^ Ident.to_string right.name) ~show:string_of_int
                (sign expected) (sign (Documentation.compare_entity left right))) entities) entities);

  finish ()
