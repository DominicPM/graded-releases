(** The library-wide pages that need no checked theory to be read: grades,
    subjects, tag lists, users of declarations and the front page's lede. *)
open Graded
open Graded_presentation
open Check

let contains text part = Option.is_some (Text.find text part)
let html = Html.to_string

let () =
  run "a grade is shown in words, with a badge linked to its place on the page of grades" (fun () ->
      check_eq "the default" ~show:Fun.id "intuitionistic logic" (Grades.words (World.Below (World.I, World.Plain)));
      check_eq "unrestricted choice" ~show:Fun.id "unrestricted choice, above every other world" (Grades.words World.Ch);
      check_eq "a logic and a choice principle" ~show:Fun.id "classical logic and dependent choice"
        (Grades.words (World.Below (World.C, World.Dc)));
      let badge = html (Grades.badge (World.Below (World.I, World.Plain))) in
      check ("the default is the quiet badge: " ^ badge)
        (contains badge "class=\"grade grade-I\"" && contains badge "href=\"grades.html#grade-I\""
         && contains badge "title=\"Grade I: intuitionistic logic\"" && contains badge "aria-label=\"Grade I: intuitionistic logic\"");
      check "an intermediate logic is marked as such"
        (contains (html (Grades.badge (World.Below (World.W, World.Plain)))) "class=\"grade grade-intermediate\"");
      check "classical logic with choice carries both marks"
        (contains (html (Grades.badge (World.Below (World.C, World.Cc)))) "class=\"grade grade-classical grade-choice\"");
      check "unrestricted choice is classical and choice"
        (contains (html (Grades.badge World.Ch)) "class=\"grade grade-classical grade-choice\""));
  run "the table of grades names every world, and so does the page" (fun () ->
      let table = Grades.search_table () in
      check "it defines the map" (String.starts_with ~prefix:"window.gradedGrades=" table && String.ends_with ~suffix:";\n" table);
      let page = html (Grades.content ()).body_html in
      List.iter (fun world ->
          let name = World_name.name world in
          check ("the table names " ^ name) (contains table ("\"" ^ name ^ "\":"));
          check ("the page has a place for " ^ name) (contains page ("id=\"" ^ String.map (function '+' -> '-' | c -> c) ("grade-" ^ name) ^ "\"")))
        World.all;
      check_eq "the page is at its path" ~show:Fun.id Grades.path (Grades.content ()).path);
  run "a subject's page is under subjects, and an empty index has none" (fun () ->
      check_eq "its path" ~show:Fun.id "subjects/Algebra.html" (Subject_page.path "Algebra");
      check "an empty library has no subject"
        (Subject_page.subjects (Entity_index.create ()) ~roots:[Theory_name.of_string "Root"] = []);
      check "and no row" (not (contains (html (Subject_page.rows [])) "<li")));
  run "a front page's lede is what precedes its first heading" (fun () ->
      let split markup = let lede, rest = Library_index.lede (Html.trusted markup) in html lede, html rest in
      check_eq "a heading divides it" ~show:(fun (a, b) -> a ^ "|" ^ b)
        ("<p>Lead.</p>", "<h2 id=\"a\">A</h2><p>More.</p>") (split "<p>Lead.</p><h2 id=\"a\">A</h2><p>More.</p>");
      check_eq "a tag that only begins like a heading does not" ~show:(fun (a, b) -> a ^ "|" ^ b)
        ("<p>Lead.</p><hr><p>More.</p>", "") (split "<p>Lead.</p><hr><p>More.</p>");
      check_eq "without one everything leads" ~show:(fun (a, b) -> a ^ "|" ^ b) ("<p>All.</p>", "") (split "<p>All.</p>"));
  run "the users of declarations are kept apart from the pages that show them" (fun () ->
      let uses = Cross_reference.create () in
      let theory = Theory_name.of_string "Algebra.Group" in
      check "no one uses anything yet" (Cross_reference.used_by uses theory 0 = []);
      check "nothing fills a page's markers" (Cross_reference.inserts uses (Entity_index.create ()) theory = []);
      check "and no theory has an asset" (Cross_reference.assets (Entity_index.create ()) uses = []);
      check_eq "the asset of a theory's further users" ~show:Fun.id "assets/uses/Algebra.Group.js" (Cross_reference.asset theory);
      check "the limit is positive" (Cross_reference.inline_limit > 0);
      check "a command has its own toggle and listing markers"
        (html (Cross_reference.toggle 3) <> html (Cross_reference.listing 3)
         && html (Cross_reference.toggle 3) <> html (Cross_reference.toggle 4)
         && html (Cross_reference.listing 3) <> html (Cross_reference.toggle 4)));
  run "a tag list with no tagged declaration is an empty page" (fun () ->
      let registry = Tag_registry.parse
          "## Tags\n\n| Tag | List | Title | Key | Link |\n| --- | --- | --- | --- | --- |\n| `results` | Results | Notable results | ordinal | https://example.test/results |\n" in
      let set = Option.get (Tag_registry.find registry "results") in
      let tagged = Tag_index.create registry in
      let page = Tag_page.content tagged (fun _ -> failwith "no item to write") set in
      check_eq "the page of the set" ~show:Fun.id (Tag_registry.page set) page.path;
      check_eq "its title" ~show:Fun.id "Notable results" page.title;
      check "it counts no declaration" (contains (html page.body_html) "0 declarations"));
  finish ()
