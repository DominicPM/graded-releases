(** A checked theory as a page: its documentation, its headings, and its
    definitions and results in order, each with its documentation typeset
    above its code, the documentation of a declaration's members
    (constructors, fields, laws) where they are written, and each proof of
    more than one line collapsed under its first line. The theories it
    re-exports, as an umbrella re-exports its directory's, are listed under
    a heading "Theories", each linked to its page with the summary sentence
    of its documentation, unless the page has an overview, which presents
    them instead. Other imports, notation,
    attribute declarations, scopes, bundles, embedded modules, methods and
    notepads are not shown, though links to what they declare still land on
    the page. Declarations inside a locale, a reopened locale or a scope are
    shown flat, at the page's margin: a locale's body follows its declaration,
    a reopened locale is stated once where its block begins, and every result
    inside either names its locale, whose popup shows what it fixes and
    assumes. Each definition and result is headed by its kind, its name
    (a permalink), the locale it is stated in, its grade, a button copying
    its link and a link to the line it begins on its theory's source page,
    and ends with the declarations that use it, which later theories may be,
    and which {!Cross_reference.splice} writes in once every theory is
    frozen. Headings, and each declaration under them, are the page's
    outline. *)

val source : Entity_index.t -> Graded.Theory_document.Presentation.t -> Source_html.t
(** The theory's source, highlighted as the editor colours it and linked as
    checking resolved it, with each import linked to the imported theory. *)

val trail : Entity_index.t -> Graded.Theory_name.t -> current:bool -> Html.t list
(** The breadcrumb to a theory through the directory theories above it, an
    item each; the last is the theory, marked as the current page when
    [current], else linked to its page. *)

val description : Graded.Documentation.t option -> string
(** The summary sentence of a theory's documentation as plain text, cut to
    at most 160 bytes, or empty when it has none: its pages' description. *)

val content : Entity_card.t -> headers:(Graded.Documentation.entity -> Html.t option) ->
  ?overview:(Documentation_html.linker -> Library_index.overview) ->
  Graded.Theory_name.t -> Graded.Theory_document.Presentation.t -> Source_html.t -> Page_content.t
(** The page's pure content, written with the theory's own cards, which
    note every declaration it links ({!Entity_card.cites}). [headers] gives
    a locale's header as highlighted HTML, as a reopened locale, perhaps of
    another theory, is shown. [overview], rendered with the page's linker, presents the
    whole library on a root's page as on the front page: the page then
    leads with its notable results, under a heading "Notable results",
    after only the lede of the theory's documentation
    ({!Library_index.lede}); the rest of the documentation follows under a
    heading "About the library", then the lists under "Lists" and the
    subjects under "Subjects". A declaration whose documentation is tagged
    shows its tags, as badges, in its head, and a tagged member shows them
    under its documentation. *)
