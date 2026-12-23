(** Documentation as HTML. Raw HTML in the source is dropped, a resolved
    reference becomes a link to its declaration with that declaration's
    popup, and TeX is left in [<span class="tex">] and
    [<div class="tex display">] placeholders, escaped, for the typesetting
    pass that follows generation. A diagram ({!Graded.Diagram}) is a
    [<figure class="diagram">] holding its text, escaped, in a [<pre>] of
    class [tikz] or [mermaid] whose [data-alt] is its caption as plain text,
    with the caption below in a [<figcaption>]: the site draws TikZ when it is
    written, and the page's script draws Mermaid when it is read. An
    interactive figure holds a companion SVG image and an inert placeholder
    naming its external script; the browser mounts it separately. *)

type linker = {
  href : Graded.Documentation.entity -> string option;
  (** Where a declaration is written, if anywhere. *)
  referenced : Graded.Documentation.entity -> unit;
  (** Told of each declaration a link names, so its popup can be included. *)
  popups : bool;
  (** Whether links carry their declaration's popup; links inside a popup
      lead on without opening popups of their own. *)
  deferred : bool;
  (** Whether a reference to a theory is written deferred, to be linked by
      {!resolve_theories} once the site's pages are all known, rather than
      by [href] now. A site freezes each theory's pages as soon as it
      checks, when a theory outside its ancestry may or may not have a page
      yet, so that only a deferred reference is the same however checking
      was ordered. *)
}

val slug : string -> string
(** A readable fragment identifier derived from a heading title. *)

val render : ?heading:(int -> string -> int * string) -> ?anchor:(string -> string) ->
  ?link:(image:bool -> string -> string) -> linker -> Cmarkit.Doc.t -> Html.t
(** The whole text of a documentation as {!Graded.Documentation.parse} reads
    it, so that text shown in several places is parsed once. [heading] receives the relative heading level (the shallowest is one) and plain title,
    and supplies the HTML level and unique identifier. By default headings
    start at level two, retain their relative nesting and receive unique
    identifiers within the text. [anchor] supplies heading permalinks. [link]
    rewrites ordinary link and image destinations in the Markdown syntax tree;
    declaration references retain their checked resolution. *)

val summary : linker -> Cmarkit.Doc.t -> Html.t
(** The first paragraph of a {!Graded.Documentation.parse}d text, which the style guide makes a summary that stands on
    its own; empty for text with none. *)

val link_tags : ?expansion:string -> linker -> Graded.Documentation.entity -> Html.t * Html.t
(** The opening and closing tags of a reference to a declaration: a link
    where it is written, and otherwise a span. Where the linker gives popups,
    each is marked [data-e], with the declaration's key as its value unless
    the link's target names it already, as the fragment of a declaration on
    its page or as a theory's page does; [expansion], an alias's expansion
    as text, is carried as [data-expansion]. *)

val resolve_theories : written:(Graded.Theory_name.t -> bool) -> ?json:bool -> string -> string
(** Replace each deferred reference to a theory ({!linker}) by the tags
    {!link_tags} writes for it when [written] says whether the theory has a
    page: a link, or else a span. With [json], the text is the inside of a
    JSON string, and the tags are escaped as such. Raise {!Publication_error.Failed} for a
    malformed deferred reference. *)

val link : linker -> Graded.Documentation.entity -> Html.t -> Html.t
(** HTML linked to a declaration, with its popup, as a reference in
    documentation is. *)

val plain : ?limit:int -> Html.t -> string
(** The text of HTML as a reader sees it: tags dropped, mathematical
    placeholders converted to readable Unicode text, entities decoded and
    each run of white space made one space, cut at a character boundary to at
    most [limit] bytes, with an ellipsis, when [limit] is given. *)

val inline_html : linker -> ?code:(string -> Html.t option) -> Cmarkit.Inline.t -> Html.t
(** Inline Markdown, such as a table cell, without a paragraph around it:
    TeX left in placeholders and raw HTML dropped. [code] may give a code
    span's HTML in place of the plain [<code>]. *)
