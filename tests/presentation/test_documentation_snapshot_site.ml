(** A durable snapshot is rendered without reopening any semantic state. *)
open Graded_presentation
open Check

module S = Documentation_snapshot

let store_named name =
  Filename.concat (temporary_directory ("graded-documentation-" ^ name ^ "-")) "documentation.bodies"

let bodies = store_named "bodies"
let store = S.Bodies.create bodies
let body = S.Bodies.add store

let theory : S.theory = {
  name = "Example";
  path = "Example.html";
  source_path = "source/Example.html";
  results = 1;
}

let empty_report : S.producer_report = {
  unresolved = []; misgraded = []; unattributed = []; tag_counts = [];
  unknown_tags = []; invalid_tags = [];
}

let snapshot : S.t = {
  title = "Example library";
  diagnostic_source = "example documentation";
  source_fingerprint = "pending";
  documentation_fingerprint = "pending";
  bodies;
  roots = ["Example"];
  theories = [theory];
  search = [S.search_of store ~theory:"Example"
               [{kind = "theory"; keyword = "theory";
                 theory = "Example"; name = "Example"; href = "Example.html"; tags = []; grades = []}]
               ["", "an exact frozen theory"]];
  pages = [
    {path = "index.html"; title = "Example library"; description = "The example library.";
     body = body "<h1>Example library</h1><h2 id=\"subjects\">Subjects</h2><a href=\"Example.html\">Example</a>";
     inserts = None; outline = None; trail_html = []; theory = None};
    {path = "Example.html"; title = "Example"; description = "An exact frozen theory.";
     body = body ("<article id=\"answer\">the exact body <a href=\"source/Example.html#L1\">source</a>"
                  ^ Html.to_string (S.Inserts.marker 0) ^ Html.to_string (S.Inserts.marker 7) ^ "</article>");
     inserts = Some (body (S.Inserts.encode [0, Html.markup "<span class=\"inserted\">used</span>"]));
     outline = Some (body "<a href=\"#answer\">answer</a>"); trail_html = ["<span>Example</span>"];
     theory = Some "Example"};
    {path = "source/Example.html"; title = "Example source"; description = "An exact frozen theory.";
     body = body "<pre id=\"L1\">theory Example <a href=\"Example.html#answer\">documentation</a></pre>";
     inserts = None; outline = None; trail_html = ["<span>Example</span>"; "<span>source</span>"];
     theory = Some "Example"};
  ];
  assets = [{path = "assets/cards.js"; body = body "window.gradedCards=new Map();\n"}];
  pictures = [];
  indexed_declarations = 0;
  producer_report = empty_report;
}

let () = S.Bodies.close store

(* The same snapshot with each page's body edited, in a store of its own. *)
let edited (snapshot : S.t) edit =
  let read = S.Bodies.read snapshot.bodies in
  let bodies = store_named "edited" in
  let store = S.Bodies.create bodies in
  let copy body = S.Bodies.add store (read body) in
  let pages = List.map (fun (page : S.page) ->
      {page with body = S.Bodies.add store (edit page (read page.body));
                 inserts = Option.map copy page.inserts; outline = Option.map copy page.outline}) snapshot.pages in
  let assets = List.map (fun (asset : S.asset) -> {asset with body = copy asset.body}) snapshot.assets in
  let search = List.map (fun (search : S.search) ->
      S.search_of store ~theory:search.theory (S.search_rows snapshot.bodies search)
        (S.search_texts snapshot.bodies search)) snapshot.search in
  S.Bodies.close store;
  {snapshot with bodies; pages; assets; search}

let read path = In_channel.with_open_bin path In_channel.input_all

(* Render a snapshot as graded_cli html does, from a file beside its store. *)
let render ?jobs ?on_page ?draw ?accept ~root ~output (snapshot : S.t) =
  let path = Filename.concat (Filename.dirname snapshot.bodies) "documentation.snapshot" in
  S.Codec.write_file path snapshot;
  S.Reader.with_file path (fun snapshot ->
      Documentation_snapshot_site.write ?jobs ?on_page ?draw ?accept ~root ~output snapshot)

let root prefix =
  let root = temporary_directory prefix in
  Out_channel.with_open_bin (Filename.concat root "Example.grd")
    (fun channel -> output_string channel "theory Example where\n");
  root

let captured root = {snapshot with
  source_fingerprint = Graded.Library_validation.fingerprint (Graded.Library_validation.snapshot_sources [root]);
  documentation_fingerprint = Library_documentation.fingerprint (Library_documentation.capture root)}

(* The snapshot of [root] with [rows] search rows of [tag_bytes] each, written
   beside a store of its own; only its path survives the call. *)
let[@inline never] written_with_rows root ~rows ~tag_bytes =
  let bodies = store_named "rows" in
  let store = S.Bodies.create bodies in
  let copy body = S.Bodies.add store (S.Bodies.read snapshot.bodies body) in
  let theory = List.hd snapshot.search in
  let texts = List.init (rows / 100) (fun _ -> "", "") in
  let search = S.search_of store ~theory:theory.theory (S.search_rows snapshot.bodies theory)
      (S.search_texts snapshot.bodies theory) :: List.init 100 (fun theory ->
      S.search_of store ~theory:"Example" (List.init (rows / 100) (fun row : S.search_entry ->
           let name = Printf.sprintf "f%d_%d" theory row in
           {kind = "fact"; keyword = "lemma"; theory = "Example"; name = "Example." ^ name;
            href = "Example.html#" ^ name; tags = [name ^ String.make tag_bytes 't']; grades = []})) texts) in
  let captured = captured root in
  let frozen = {captured with bodies; search;
                pages = List.map (fun (page : S.page) ->
                    {page with body = copy page.body; inserts = Option.map copy page.inserts;
                               outline = Option.map copy page.outline}) snapshot.pages;
                assets = List.map (fun (asset : S.asset) -> {asset with body = copy asset.body}) snapshot.assets} in
  S.Bodies.close store;
  let path = Filename.concat (Filename.dirname bodies) "documentation.snapshot" in
  S.Codec.write_file path frozen;
  path

(* The most words live, after a full collection, while any page is written. *)
let live_while_pages_are_written root path =
  let peak = ref 0 in
  let on_page () = Gc.full_major (); peak := max !peak (Gc.stat ()).live_words in
  let output = Filename.concat (temporary_directory "graded-snapshot-memory-") "html" in
  S.Reader.with_file path (fun snapshot -> ignore (Documentation_snapshot_site.write ~jobs:1 ~on_page ~root ~output snapshot));
  !peak

let () =
  run "the snapshot renderer writes exact pages and bounded generated shards" (fun () ->
      let parent = temporary_directory "graded-snapshot-site-" in
      let root = root "graded-snapshot-site-root-" in
      let output = Filename.concat parent "html" in
      let written = Atomic.make 0 in
      let report = render ~jobs:2 ~on_page:(fun () -> Atomic.incr written)
          ~root ~output (captured root) in
      check "the exact page inventory is published"
        (report.pages = 3 && report.declarations = 0 && Documentation_snapshot_site.clean report);
      check "progress counts every page once" (Atomic.get written = 3);
      check "the frozen body reaches its page"
        (contains (read (Filename.concat output "Example.html")) "the exact body");
      check "a page's inserts fill its markers, and a marker without one leaves nothing"
        (let page = read (Filename.concat output "Example.html") in
         contains page "<a href=\"source/Example.html#L1\">source</a><span class=\"inserted\">used</span></article>"
         && not (contains page "graded-insert"));
      check "captured and generated assets are present"
        (Sys.file_exists (Filename.concat output "assets/cards.js")
         && Sys.file_exists (Filename.concat output "assets/library-tree.js")
         && Sys.file_exists (Filename.concat output "assets/search-index.js")
         && Sys.file_exists (Filename.concat output "assets/search/entries.js")
         && Sys.file_exists (Filename.concat output "assets/search/text/0.js"));
      check "the library tree bytes are canonical"
        (read (Filename.concat output "assets/library-tree.js")
         = "window.gradedTree=([[\"Example\",1]]);\n");
      check "the search spool is removed before publication"
        (not (Array.exists (String.starts_with ~prefix:".graded-search-spool-") (Sys.readdir parent))));

  run "a changed publication input cannot replace an existing site" (fun () ->
      let parent = temporary_directory "graded-snapshot-input-" in
      let root = root "graded-snapshot-input-root-" in
      let output = Filename.concat parent "html" in
      let guarded = captured root in
      ignore (render ~root ~output guarded);
      let before = read (Filename.concat output "index.html") in
      let accept _ =
        Out_channel.with_open_bin (Filename.concat root "README.md")
          (fun channel -> output_string channel "changed during rendering\n");
        true in
      check "the stale snapshot is refused"
        (match render ~root ~output ~accept guarded with
         | _ -> false
         | exception Publication_error.Failed message -> contains message "documentation inputs changed");
      check "the previous publication remains byte-identical"
        (read (Filename.concat output "index.html") = before));

  run "captured assets cannot replace renderer-owned assets" (fun () ->
      let parent = temporary_directory "graded-snapshot-collision-" in
      let root = root "graded-snapshot-collision-root-" in
      let output = Filename.concat parent "html" in
      let collision = {(captured root) with assets = [{path = "assets/search-index.js"; body = (List.hd snapshot.assets).body}]} in
      check "the collision is rejected before publication"
        (match render ~root ~output collision with
         | _ -> false
         | exception Invalid_argument message -> contains message "collides"));

  run "TikZ failures retain every exact occurrence and links are scanned after rendering" (fun () ->
      let parent = temporary_directory "graded-snapshot-pictures-" in
      let root = root "graded-snapshot-pictures-root-" in
      let output = Filename.concat parent "html" in
      let tex = "\\begin{tikzpicture}\\draw (0,0)--(1,0);\\end{tikzpicture}" in
      let key = Digest.to_hex (Digest.string tex) in
      let placeholder alt = Html.to_string (Html.element "pre" ~attributes:["class", "tikz"; "data-alt", alt] (Html.text tex)) in
      let picture : S.picture = {key; tex; occurrences = [
          {page = "Example.html"; ordinal = 0; source_uri = "file:///Example.grd"; fence_line = 10; alt = "first"};
          {page = "Example.html"; ordinal = 1; source_uri = "file:///Example.grd"; fence_line = 20; alt = "second"};
        ]} in
      let pictured = {(edited (captured root) (fun page body ->
          if page.path = "index.html" then body ^ "<a href=\"missing.html\">again</a><a href=\"Example.html#answer-not\">far</a>"
          else if page.path <> "Example.html" then body else
            body ^ placeholder "first" ^ placeholder "second" ^ "<a href=\"missing.html\">missing</a>"
            ^ "<a href=\"source/Example.html#absent\">absent</a><a href=\"#answer\">here</a>"
            ^ "<a href=\"#answer-not\">near</a><a href=\"source/Example.html#L1\">found</a>"
            ^ "<span id=\"answer\"></span><img src=\"assets/absent.svg\" alt=\"\">"))
                      with pictures = [picture]} in
      let calls = ref 0 in
      let draw _ = incr calls; Error {Tikz.message = "broken"; line = Some 2} in
      let report = render ~root ~output ~draw pictured in
      check "one distinct source is attempted once" (!calls = 1 && report.pictures = 1);
      check "each failed occurrence keeps its own source line"
        (List.map (fun (failure : Documentation_snapshot_site.undrawn) -> failure.location) report.undrawn
         = [Some ("file:///Example.grd", 12); Some ("file:///Example.grd", 22)]);
      check "a link introduced in the final body is diagnosed"
        (List.mem ("Example.html", "missing.html") report.dangling);
      check "a place several pages link is reported once, for the first page by name"
        (not (List.exists (fun (page, _) -> page = "index.html") report.dangling));
      check_eq "fragments are looked up on their own pages, exactly"
        ~show:(String.concat " ")
        ["#answer-not"; "assets/absent.svg"; "missing.html"; "source/Example.html#absent"]
        (List.sort compare (List.filter_map (fun (page, href) ->
             if page = "Example.html" then Some href else None) report.dangling));
      check_eq "an anchor a page defines twice is diagnosed" ~show:(fun found ->
          String.concat " " (List.map (fun (page, id) -> page ^ "#" ^ id) found))
        ["Example.html", "answer"] report.duplicate_ids;
      check "a repeated anchor leaves the site unclean" (not (Documentation_snapshot_site.clean report)));

  run "the renderer checks the picture manifest against frozen placeholders" (fun () ->
      let root = root "graded-snapshot-manifest-root-" in
      let output = Filename.concat (temporary_directory "graded-snapshot-manifest-") "html" in
      let tex = "\\begin{tikzpicture}\\end{tikzpicture}" in
      let picture : S.picture = {key = Digest.to_hex (Digest.string tex); tex; occurrences = [
          {page = "Example.html"; ordinal = 0; source_uri = "file:///Example.grd"; fence_line = 1; alt = "different"}
        ]} in
      let corrupt = {(edited (captured root) (fun page body ->
          if page.path <> "Example.html" then body else
            body ^ Html.to_string (Html.element "pre" ~attributes:["class", "tikz"; "data-alt", "written"] (Html.text tex))))
                     with pictures = [picture]} in
      check "a stale alternative text is refused"
        (match render ~root ~output corrupt with
         | _ -> false
         | exception Invalid_argument message -> contains message "does not match"));

  run "pages are written without holding the search rows that follow them" (fun () ->
      let root = root "graded-snapshot-memory-root-" in
      let rows = 20_000 and tag_bytes = 400 in
      let few = live_while_pages_are_written root (written_with_rows root ~rows:100 ~tag_bytes) in
      let many = live_while_pages_are_written root (written_with_rows root ~rows ~tag_bytes) in
      let payload_words = rows * tag_bytes / (Sys.word_size / 8) in
      check (Printf.sprintf "rows of %d words leave %d more live while pages are written" payload_words (many - few))
        (many - few < payload_words / 20));
  finish ()
