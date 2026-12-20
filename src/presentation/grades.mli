(** Grades as a site shows them: one badge wherever a grade appears, naming
    its world in words and linking to the site's page of grades, which sets
    out the worlds and their order. *)

val words : Graded.World.t -> string
(** A world in words, such as ["classical logic and dependent choice"]. *)

val badge : Graded.World.t -> Html.t
(** A grade's badge: the world's stable name, linked to its place on the
    page of grades, with the world in words as its title and accessible
    name. Its classes place the world in the order: [grade-I] for the
    default, quieter than the rest; [grade-intermediate] or
    [grade-classical] for the logic; and [grade-choice] for a world with a
    choice principle. *)

val search_table : unit -> string
(** A script defining [window.gradedGrades], a map from each world's stable
    name to its badge's classes and its words, from which search results
    draw the same badges. *)

val path : string
(** The page of grades, relative to the site. *)

val content : unit -> Page_content.t
(** Pure page content explaining every world and its order. *)
