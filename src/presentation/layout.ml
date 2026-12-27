[@@@warning "+4"]

(** The page frame; see the interface. *)

let base path =
  String.concat "" (List.init (List.length (String.split_on_char '/' path) - 1) (fun _ -> "../"))

let url_path path = String.concat "/" (List.map Html.fragment (String.split_on_char '/' path))

let self ~path fragment = (if base path = "" then "" else url_path path) ^ "#" ^ Html.fragment fragment

let breakable name = Html.concat ~separator:(Html.markup ".<wbr>") (List.map Html.text (String.split_on_char '.' name))

let reserved_ids = ["main"; "sidebar"; "tab-contents"; "tab-library"; "panel-contents";
                    "panel-library"; "graded-search"; "graded-results"; "graded-popup"; "graded-status"; "graded-glyphs"]

type book = { title : string; navigation : Html.t }

let frame ?book ~path ~title ?(description = "") ?outline ?(trail = []) ?theory () =
  let opening = Html.buffer 16384 in
  let buffer = ref opening in
  let add markup = Html.add !buffer (Html.markup markup) and put html = Html.add !buffer html in
  add "<!DOCTYPE html>\n<html lang=\"en-GB\">\n<head>\n<meta charset=\"utf-8\">\n";
  add "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n";
  add "<meta name=\"color-scheme\" content=\"light dark\">\n";
  (* The front page names the site; every other page names the site after
     itself, so that a tab or bookmark says where it belongs. *)
  put (Html.element "title" (Html.text (if path = "index.html" then title else title ^ " · " ^ Option.fold ~none:"Graded" ~some:(fun book -> book.title) book)));
  add "\n";
  put (Html.void "meta" ~attributes:["name", "description"; "content",
                                     if description = "" then Option.fold ~none:"Checked mathematics developed from foundational definitions to major results." ~some:(fun book -> book.title) book
                                     else description]);
  add "\n";
  (match base path with "" -> () | base -> put (Html.void "base" ~attributes:["href", base]); add "\n");
  add "<link rel=\"icon\" href=\"assets/favicon.svg\" type=\"image/svg+xml\">\n";
  add "<link rel=\"stylesheet\" href=\"assets/site.css\">\n";
  add "<script>document.documentElement.classList.add('js');try{var t=localStorage.getItem('graded-theme');if(t)document.documentElement.dataset.theme=t}catch(e){}</script>\n";
  add "</head>\n";
  add "<body data-page=\"";
  put (Html.attribute path);
  add "\"";
  Option.iter (fun theory -> add " data-theory=\""; put (Html.attribute theory); add "\"") theory;
  add ">\n";
  put (Html.element "a" ~attributes:["class", "skip"; "href", self ~path "main"] (Html.text "Skip to content"));
  add "\n";
  add "<header class=\"bar\">\n";
  add "<button class=\"menu\" type=\"button\" aria-controls=\"sidebar\" aria-expanded=\"false\" aria-label=\"Show navigation\"><span aria-hidden=\"true\"></span></button>\n";
  add "<a class=\"home\" href=\"index.html\" aria-label=\"Graded documentation home\">";
  add "<span class=\"brand-mark\" aria-hidden=\"true\">";
  add "<img class=\"mark-light\" src=\"assets/graded-mark-light.svg\" alt=\"\">";
  add "<img class=\"mark-dark\" src=\"assets/graded-mark-dark.svg\" alt=\"\"></span>";
  put (Html.element "span" (Html.text (Option.fold ~none:"Graded" ~some:(fun book -> book.title) book)));
  add "</a>\n";
  if trail <> [] then begin
    add "<nav class=\"trail\" aria-label=\"Breadcrumb\"><ol>";
    List.iter (fun item -> put (Html.element "li" item)) trail;
    add "</ol></nav>\n"
  end
  else add "<div class=\"trail\"></div>\n";
  if book = None then begin
    add "<div class=\"search\" role=\"search\">\n";
    add "<input id=\"graded-search\" type=\"search\" placeholder=\"Search names, statements, #tags\" autocomplete=\"off\" \
         spellcheck=\"false\" aria-label=\"Search names, statements and documentation\" role=\"combobox\" \
         aria-autocomplete=\"list\" aria-expanded=\"false\" aria-controls=\"graded-results-list\">\
         <kbd class=\"hint\" aria-hidden=\"true\">/</kbd>\n";
    add "<div id=\"graded-results\" hidden><ul id=\"graded-results-list\" role=\"listbox\" aria-label=\"Search results\"></ul><div class=\"search-status\"></div></div>\n";
    add "</div>\n";
    add "<button class=\"toggle-proofs\" type=\"button\" aria-pressed=\"false\" title=\"Expand or collapse every proof\">Proofs</button>\n";
  end;
  add "<button class=\"toggle-theme\" type=\"button\" aria-label=\"Switch between light and dark\" \
       title=\"Switch between light and dark\"><span aria-hidden=\"true\"></span></button>\n";
  add "</header>\n<div class=\"layout\">\n";
  (* The sidebar: the page's contents, where it has any, and the library. *)
  add (if book = None then "<aside class=\"sidebar\" id=\"sidebar\" aria-label=\"Navigation\">\n"
       else "<aside class=\"sidebar book-sidebar\" id=\"sidebar\" aria-label=\"Navigation\">\n");
  (match book with
   | Some book ->
       add "<nav class=\"tree book-navigation\" aria-label=\"Chapters\">";
       put book.navigation;
       add "</nav>";
       Option.iter (fun outline -> put (Html.element "nav" ~attributes:["class", "outline"; "aria-label", "On this page"] outline)) outline
   | None ->
       add "<button class=\"button toggle-proofs in-drawer\" type=\"button\" aria-pressed=\"false\">Proofs</button>\n";
       add "<div class=\"tabs\" role=\"tablist\" aria-label=\"Navigation\">";
       if outline <> None then
         add "<button type=\"button\" role=\"tab\" id=\"tab-contents\" aria-controls=\"panel-contents\" aria-selected=\"true\">Contents</button>";
       add (if outline = None then
              "<button type=\"button\" role=\"tab\" id=\"tab-library\" aria-controls=\"panel-library\" aria-selected=\"true\">Library</button>"
            else
              "<button type=\"button\" role=\"tab\" id=\"tab-library\" aria-controls=\"panel-library\" aria-selected=\"false\" tabindex=\"-1\">Library</button>");
       add "</div>\n";
       Option.iter (fun outline ->
           add "<div class=\"panel\" id=\"panel-contents\" role=\"tabpanel\" aria-labelledby=\"tab-contents\">\n<nav class=\"outline\" aria-label=\"On this page\">\n";
           (* What the dots beside declarations mean, said once. *)
           if Graded.Text.find (Html.to_string outline) "class=\"entry" <> None then
             add "<p class=\"legend\"><span class=\"role-theorem\">theorem</span><span class=\"role-proposition\">proposition or corollary</span>\
                  <span class=\"role-lemma\">lemma</span><span class=\"definition\">definition</span></p>\n";
           put outline;
           add "</nav>\n</div>\n") outline;
       add (if outline = None then "<div class=\"panel\" id=\"panel-library\" role=\"tabpanel\" aria-labelledby=\"tab-library\">\n"
            else "<div class=\"panel\" id=\"panel-library\" role=\"tabpanel\" aria-labelledby=\"tab-library\" hidden>\n");
       add "<nav class=\"tree\" aria-label=\"Library\">\n";
       add "<input class=\"filter\" type=\"search\" placeholder=\"Filter theories\" aria-label=\"Filter theories\" autocomplete=\"off\" spellcheck=\"false\">\n";
       add "<ul class=\"tree-root\" aria-label=\"Theories\"></ul>\n";
       add "<p class=\"fallback\"><a href=\"index.html#subjects\">The library by subject</a></p>\n";
       add "</nav>\n</div>\n";
  ());
  add "</aside>\n";
  add "<main id=\"main\" tabindex=\"-1\">\n";
  let closing = Html.buffer 4096 in
  buffer := closing;
  add "</main>\n</div>\n";
  (match book with
   | Some _ -> add "<footer class=\"site\"><p>Graded documentation. Code examples are illustrative; rendering this book does not check proofs.</p></footer>\n"
   | None ->
       add "<footer class=\"site\">\n<p>Written by <code>graded_cli html</code> from the checked theories. ";
       add "<span class=\"js-only\">Press <kbd>/</kbd> to search, <kbd>Alt</kbd>+<kbd>↓</kbd> on a linked name to enter its popup and <kbd>Esc</kbd> to close it.</span></p>\n</footer>\n";
  ());
  (* The popup describes the reference that has the focus or the pointer and
     never takes the focus itself: it is a labelled group, not a dialog. *)
  add "<div id=\"graded-popup\" role=\"group\" aria-label=\"Declaration details\" hidden></div>\n";
  add "<div id=\"graded-status\" class=\"visually-hidden\" role=\"status\" aria-live=\"polite\"></div>\n";
  add "<script src=\"assets/site.js\"></script>\n<script src=\"assets/figures.js\"></script>\n</body>\n</html>\n";
  Html.contents opening, Html.contents closing

let page ?book ~path ~title ?description ?outline ?trail ?theory main =
  let opening, closing = frame ?book ~path ~title ?description ?outline ?trail ?theory () in
  Html.concat [opening; main; closing]
