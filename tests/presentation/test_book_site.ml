(** Prose books share Graded's renderer without loading theories. *)
open Graded
open Graded_presentation
open Check

let write path text =
  Graded_core.File.make_directory (Filename.dirname path);
  Out_channel.with_open_bin path (fun channel -> output_string channel text)
let read path = In_channel.with_open_bin path In_channel.input_all
let contains text part = Option.is_some (Text.find text part)
let rejects action = match action () with _ -> false | exception Publication_error.Failed _ | exception Unix.Unix_error _ | exception Figure_assets.Rejected _ -> true

let () =
  run "standalone Markdown retains exact source coordinates" (fun () ->
      let text = "α\r\n\\bad\r\n" in
      let source = Source.make ~uri:"file:///chapter.md" ~version:0 text in
      let block = Documentation.markdown source in
      check_eq "Markdown bytes are unchanged" ~show:Fun.id text (Documentation.text block);
      let range = Documentation.source_range block 4 8 in
      check "ranges belong to the original multibyte CRLF source" (range.source == source && range.start = 4 && range.stop = 8);
      let _, warnings = Documentation.analyse block ~resolve:(fun _ _ -> []) in
      check "the command warning is on the real second line" (List.exists (fun (diagnostic : Diagnostic.t) ->
          diagnostic.primary.start = 4 && (Source.position source diagnostic.primary.start).line = 1) warnings));

  run "nested books rewrite links and use the shared safe rendering pipeline" (fun () ->
      let repository = temporary_directory "graded-book-" in
      let root = Filename.concat repository "docs" and output = Filename.concat repository "published" in
      write (Filename.concat root "book.json") {|{"title":"Example book","chapters":[{"title":"Overview","file":"README.md"},{"title":"Language","file":"language/README.md","children":[{"title":"First steps","file":"language/first.md"}]}]}|};
      write (Filename.concat repository "src/tool.ml") "let tool = ()\n";
      write (Filename.concat repository "guide.md") "# Source guide\n\n## Repeated\n\n## Repeated\n";
      write (Filename.concat root "image.svg") "<svg xmlns=\"http://www.w3.org/2000/svg\"/>";
      write (Filename.concat root "README.md") "# Welcome\n\n[First](language/first.md#repeated-1) [Guide](../guide.md#source-guide) [Repeated source](../guide.md#repeated-1) [Source](../src/tool.ml) [Directory](../src/)\n\n![Preview](image.svg)\n\n$x+1$\n\n<script>alert(1)</script>\n";
      write (Filename.concat root "language/README.md") "# Language\n\n[Home](../README.md#welcome)\n";
      write (Filename.concat root "language/first.md") "# First steps\n\n## Main\n\n## Main-2\n\n[Suffixed main](#main-2)\n\n## Repeated\n\n## Repeated\n\n## Repeated-1\n\n[Explicit suffix](#repeated-1-1)\n\n[Local main](#main)\n\n[Back](../README.md#welcome)\n\n```mermaid A path to [home](../README.md#welcome)\ngraph LR\n A --> B\n```\n\n```tikz A line\n\\begin{tikzpicture}\\draw (0,0) -- (1,0);\\end{tikzpicture}\n```\n";
      let draw _ = Ok "<svg xmlns=\"http://www.w3.org/2000/svg\"><defs><path id=\"line\"/></defs><use href=\"#line\"/></svg>" in
      let source : Book_site.repository = {root = repository; files = "https://example.test/blob/main"; directories = "https://example.test/tree/main"; anchors = Github} in
      let publish () = Book_site.write ~draw ~repository:source ~root ~output () in
      let report = publish () in
      check_eq "each chapter is rendered" ~show:string_of_int 3 report.pages;
      let home = read (Filename.concat output "index.html") and nested = read (Filename.concat output "language/first.html") in
      check "chapter links become local output links" (contains home "language/first.html#repeated-2");
      check "repository links use validated web destinations" (contains home "https://example.test/blob/main/src/tool.ml" && contains home "https://example.test/tree/main/src" && contains home "guide.md#source-guide");
      check "images are carried locally" (contains home "assets/book/" && not (contains home "src=\"image.svg\""));
      check "the shared renderer preserves maths and escapes raw HTML" (contains home "class=\"tex\"" && not (contains home "alert(1)"));
      check "book chrome is honest and navigable" (not (contains home "toggle-proofs") && not (contains home "graded-search") && contains nested "aria-current=\"page\"" && contains nested "rel=\"prev\"" && contains nested "Code examples are illustrative");
      check "nested headings and SVG references account for the base URL" (contains nested "language/first.html#repeated" && contains nested "href=\"language/first.html#dt");
      check "Mermaid uses the common diagram renderer" (contains nested "class=\"mermaid\"");
      check "heading anchors avoid chrome and source links follow the rewritten identifier"
        (contains nested "id=\"main-2\"" && contains nested "href=\"language/first.html#main-2\"");
      check "actual suffixed headings cannot collide with generated suffixes"
        (contains nested "id=\"main-2-2\"" && contains nested "href=\"language/first.html#main-2-2\""
         && contains nested "href=\"language/first.html#repeated-1\"");
      check "caption links use the chapter mapping" (contains nested "href=\"index.html#welcome\">home</a>");
      check "cancellation refuses a publication" (match Book_site.write ~cancelled:(fun () -> true) ~root ~output () with
          | _ -> false | exception Control_exception.Cancelled -> true);
      write (Filename.concat root Site_directory.marker) "A previously generated site marker.\n";
      check "a marked source root cannot be replaced" (rejects (fun () -> Book_site.write ~root ~output:root ()));
      check "the final typesetting publication is checked too"
        (rejects (fun () -> Book_site.write ~repository:source ~publication_output:root ~root ~output ()));
      check "source Markdown survives overlap rejection" (Sys.file_exists (Filename.concat root "README.md"));
      let global_output = Filename.concat repository "published-global" in
      ignore (Book_site.write ~draw ~repository:{source with root = "/"} ~root ~output:global_output ());
      let global_home = read (Filename.concat global_output "index.html") in
      check "filesystem-root repository paths retain their first character"
        (contains global_home (source.files ^ Layout.url_path (Unix.realpath (Filename.concat repository "src/tool.ml"))));
      write (Filename.concat root "language/first.md") "# First steps\n[Missing](missing.md)\n";
      check "a bad source link refuses publication" (rejects publish);
      check_eq "the prior site survives link failure" ~show:Fun.id nested (read (Filename.concat output "language/first.html"));
      write (Filename.concat root "language/first.md") "# First steps\n[Missing anchor](../README.md#absent)\n";
      check "a missing output anchor refuses publication" (rejects publish);
      check_eq "the prior site survives anchor failure" ~show:Fun.id home (read (Filename.concat output "index.html"));
      let outside = temporary_directory "graded-book-outside-" in
      write (Filename.concat outside "escape.md") "# Escape\n";
      Unix.symlink (Filename.concat outside "escape.md") (Filename.concat root "escape.md");
      write (Filename.concat root "language/first.md") "# First steps\n[Escape](../escape.md)\n";
      check "a symlink cannot escape the configured repository" (rejects publish);
      write (Filename.concat root "language/first.md") "# First steps\n\n```interactive A board\nassets/diagrams/board.js\n```\n";
      write (Filename.concat root "assets/diagrams/board.js") (String.make (16 * 1024 * 1024 + 1) 'x');
      write (Filename.concat root "assets/diagrams/board.svg") "<svg/>";
      check "interactive assets obey the shared byte limit" (rejects (fun () -> Book_site.write ~draw ~asset_root:root ~repository:source ~root ~output ())));

  run "chapter paths are encoded before SVG and self-link emission" (fun () ->
      let root = temporary_directory "graded-book-paths-" in
      let output = Filename.concat root "published" in
      let chapter = "nested/q\" onload=\"alert(1)?#x.md" in
      let json = Graded_wire.Json.Object ["title", String "Paths"; "chapters", Array [
          Object ["title", String "Home"; "file", String "README.md"];
          Object ["title", String "Quoted path"; "file", String chapter]]] in
      write (Filename.concat root "book.json") (Graded_wire.Json.encode json);
      write (Filename.concat root "README.md") "# Home\n";
      write (Filename.concat root chapter) "# Diagram\n\n```tikz A line\n\\begin{tikzpicture}\\draw (0,0) -- (1,0);\\end{tikzpicture}\n```\n";
      let draw _ = Ok "<svg><path id=\"line\"/><use href=\"#line\"/></svg>" in
      ignore (Book_site.write ~draw ~root ~output ());
      let html = read (Filename.concat output (String.sub chapter 0 (String.length chapter - 3) ^ ".html")) in
      check "authored filename bytes cannot become SVG attributes" (not (contains html " onload=\"alert(1)"));
      check "query and fragment filename bytes remain encoded in URLs" (contains html "%3F%23x.html#"));
  finish ()
