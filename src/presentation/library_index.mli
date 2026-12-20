(** The site's front page, presenting the library's notable results and
    its subjects, and the library tree its pages draw. *)

type overview = {
  results : Html.t;
  (** The catalogue's notable results, by area; empty without a catalogue. *)
  outline : Html.t;
  (** The outline entries of the catalogue's areas. *)
  lists : Html.t;
  (** The lists declarations are tagged from, each linking its page with
      the number of declarations tagged; empty without any. *)
  subjects : Html.t;
  (** The subjects, from {!Subject_page.rows}. *)
}
(** What the front page and a root's page present of the whole library, in
    that order, with the rest of the root's documentation following the
    results. *)

val overview : Entity_index.t -> grades:(Graded.Documentation.entity -> Graded.World.t list) -> tags:Tag_index.t ->
  roots:Graded.Theory_name.t list -> catalogue:Catalogue.area list ->
  Documentation_html.linker -> overview * Catalogue.report
(** The overview, rendered with a page's linker, and what the catalogue
    found wrong with the README. [grades] gives those of each fact the
    catalogue names ({!Catalogue.named}). *)

val content : Entity_index.t -> referenced:(Graded.Documentation.entity -> unit) ->
  grades:(Graded.Documentation.entity -> Graded.World.t list) -> tags:Tag_index.t ->
  roots:Graded.Theory_name.t list -> catalogue:Catalogue.area list -> introduction:Graded.Documentation.t option ->
  Page_content.t * Catalogue.report
(** The lede of [introduction], the first root's documentation, then the {!overview}:
    the notable results under a heading "Notable results", the rest of the
    documentation under "About the library", the lists under "Lists" and
    the subjects under "Subjects". Also what the catalogue found wrong with
    the README. [referenced] is told of every declaration the page links. *)

val lede : Html.t -> Html.t * Html.t
(** Rendered documentation divided at its first heading: the lede, which
    introduces a page, and the rest. *)
