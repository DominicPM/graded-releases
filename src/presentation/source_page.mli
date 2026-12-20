(** A theory's whole source as a page: every line, numbered by the
    stylesheet and anchored [L1], [L2], …, with its number leading to it
    where the page's script runs, highlighted as the editor colours it and
    linked as checking resolved it, with each name's popup. The first line of each
    command its theory's page shows carries how many lines the command
    spans, from its documentation to its end, and a link back to the
    declaration on that page. Definitions and results link here, to the
    line they begin. *)

val trail : Entity_index.t -> Graded.Theory_name.t -> Html.t list
(** The breadcrumb to a theory's source page: the theory's
    ({!Theory_page.trail}), linked, then the source itself. *)

val content : Entity_card.t -> Graded.Theory_name.t ->
  Graded.Theory_document.Presentation.t -> Source_html.t -> Page_content.t
(** Pure source-page content, written to {!Entity_index.source_page} after
    the shared site frame is added, with the theory's own cards, which note
    every declaration it links. *)
