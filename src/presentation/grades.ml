[@@@warning "+4"]

(** Grades as a site shows them; see the interface. *)
open Graded

let path = "grades.html"

let levels = World.[I; Kp; W; D; Sm; C; C_bpi]
let choices = World.[Plain; Cc; Dc]

let level_words = function
  | World.I -> "intuitionistic logic"
  | Kp -> "intuitionistic logic with the Kreisel–Putnam axiom"
  | W -> "intuitionistic logic with weak excluded middle"
  | D -> "intuitionistic logic with prelinearity"
  | Sm -> "Smetanich's logic"
  | C -> "classical logic"
  | C_bpi -> "classical logic with the Boolean prime ideal theorem"

let choice_words = function
  | World.Plain -> None
  | Cc -> Some "countable choice"
  | Dc -> Some "dependent choice"

let words world = match World.coordinates world with
  | None -> "unrestricted choice, above every other world"
  | Some (level, choice) ->
      level_words level ^ Option.fold ~none:"" ~some:(fun choice -> " and " ^ choice) (choice_words choice)

(* The named worlds have fixed classes; the rest are computed. *)
let[@warning "-4"] classes world = match World.coordinates world with
  | None -> "grade grade-classical grade-choice"
  | Some (World.I, Plain) -> "grade grade-I"
  | Some (level, choice) ->
      "grade" ^ (match level with World.I -> "" | C | C_bpi -> " grade-classical" | Kp | W | D | Sm -> " grade-intermediate")
      ^ (if choice = World.Plain then "" else " grade-choice")

let anchor world = "grade-" ^ String.map (function '+' -> '-' | c -> c) (World_name.name world)

let titled world = Printf.sprintf "Grade %s: %s" (World_name.name world) (words world)

let badge world =
  Html.element "a" ~attributes:["class", classes world; "href", path ^ "#" ^ anchor world;
                                "title", titled world; "aria-label", titled world]
    (Html.text (World_name.name world))

let search_table () =
  let open Graded_wire.Json in
  "window.gradedGrades=" ^ encode ~max_bytes:(1024 * 1024) (Object (List.map (fun world ->
      World_name.name world, Array [String (classes world); String (words world)]) World.all)) ^ ";\n"

let content () =
  let buffer = Html.buffer 8192 in
  let add markup = Html.add buffer (Html.markup markup) and put = Html.add buffer in
  add "<header class=\"theory\">\n<p class=\"eyebrow\">Logic</p>\n<h1>Grades</h1>\n</header>\n";
  add "<div class=\"doc\">\n";
  add "<p>Every theorem records its <em>grade</em>: the logical world its proof needs. The kernel computes it from \
       the principles the proof uses and the grades of the theorems it cites, and never lets a theorem of a stronger \
       world be used silently in a weaker one. Intuitionistic logic, grade I, is the default.</p>\n";
  add "<p>Below unrestricted choice, a world pairs a logic with a choice principle, and one world is at least as \
       strong as another when it is at least as strong in both. The logics run from intuitionistic logic, I, through \
       the Kreisel–Putnam axiom, Kp, weak excluded middle, W, prelinearity, D, and Smetanich's logic, Sm, to classical \
       logic, C, and classical logic with the Boolean prime ideal theorem, C+BPI; the choice principles are countable \
       choice, Cc, and dependent choice, Dc. Unrestricted choice, Ch, is above every other world.</p>\n";
  add "<p>A grade's outline shows its logic: faint for I, dashed for the logics between I and C, and solid for \
       classical logic. A shaded grade has a choice principle.</p>\n";
  add "<div class=\"doc-table\"><table class=\"grades\">\n<caption>The worlds, by logic and choice principle</caption>\n";
  add "<thead><tr><th scope=\"col\">Logic</th><th scope=\"col\">No choice</th><th scope=\"col\">Countable choice</th>\
       <th scope=\"col\">Dependent choice</th></tr></thead>\n<tbody>\n";
  let cell ?(attributes = []) world = Html.element "td" ~attributes:(("id", anchor world) :: attributes) (badge world) in
  let row heading cells =
    put (Html.element "tr" Html.(element "th" ~attributes:["scope", "row"] (text heading) ++ concat cells));
    add "\n" in
  List.iter (fun level ->
      row (String.capitalize_ascii (level_words level)) (List.map (fun choice -> cell (World.make level choice)) choices))
    levels;
  row "Unrestricted choice" [cell ~attributes:["colspan", "3"] World.choice];
  add "</tbody>\n</table></div>\n</div>\n";
  {Page_content.path; title = "Grades";
   description = "The logical worlds a theorem's grade names, and their order.";
   outline = None; trail = [Html.markup "<span aria-current=\"page\">Grades</span>"]; theory = None;
   body_html = Html.contents buffer}
