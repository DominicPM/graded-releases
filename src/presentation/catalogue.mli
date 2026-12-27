(** The library's notable results, as a library catalogue describes
    them, presented on the site's front page.

    The selected Markdown is the one place the catalogue is kept: under each [##]
    heading naming an area, a table whose header is [Result | Fact | Grade]
    lists results, each with the facts that state it, written as code spans,
    and its grade. A paragraph [Subject: Dir] in the area names the
    directory under the theory root, whose subject page the area
    links. A fact's name is canonical, or relative to the name before
    it in the same cell: [`disc_jordan_measurable`] after
    [`Geometry.Jordan.Circle.disc_has_jordan_area`] names a fact of the same
    theory, or locale, as the longest such prefix that makes it a declaration;
    after a theory's name, as in [`Category.Kan.Basic`: `left_kan_extension`],
    a name is first read within that theory.
    A name may also be a theory's, and a fact may be named through the theory
    that declares it: [`Geometry.Euclidean.Feuerbach.EuclideanPlane.feuerbach`]
    is the fact [Geometry.Euclidean.Plane.EuclideanPlane.feuerbach], which
    that theory declares in the reopened locale. The site links every name to the
    declaration it resolves to, and reports those that resolve to none.

    The grade cell names the grade of the result, the strongest its facts
    are proved at; where they differ it may list theirs, separated by
    commas, as [I, C] for a constructive fact stated beside a classical one.
    The site shows the grades the kernel records for the facts, and reports
    a cell naming a grade none of them has, or omitting the strongest. *)

type entry = {
  result : Cmarkit.Inline.t;  (** What is proved, in the catalogue's words. *)
  facts : Cmarkit.Inline.t;  (** The facts, in code spans, with any connecting words. *)
  grade : string;  (** The grade cell, as written. *)
}

type area = {
  title : string;
  subject : string option;  (** The directory its [Subject:] line names. *)
  entries : entry list;
}

val parse : string -> area list
(** The catalogue in Markdown text: each level-two heading followed by a
    [Result | Fact | Grade] table, in order, with the subject its section
    names. Other headings and tables are not part of it. *)

val within : roots:string list -> theories:string list -> area list -> area list
(** The catalogue a site of the named [theories] can link. A fact's name
    belongs to the longest dot-separated prefix of it that is a theory file
    under one of [roots], those of the libraries the site spans; an entry with a fact belonging to a theory outside
    [theories] is dropped, and so is an area left empty. A name that no
    theory file owns is kept, so that a misspelling still reaches the
    catalogue's missing-name report. *)

val unknown_subjects : roots:string list -> area list -> area list
(** The areas whose [Subject:] names no directory directly under any of
    [roots]: the subject must be one path component, and a directory. *)

type misgraded = {
  names : string list;  (** The names in the fact cell, as written. *)
  stated : string list;  (** The grades the cell states. *)
  proved : string list;  (** The grades the kernel records for the facts, by {!Graded.World_name}. *)
}
(** An entry whose grade cell names a grade none of its facts is proved at,
    or not the strongest of theirs. *)

type report = {
  unresolved : string list;  (** Every name that resolves to no declaration, in order. *)
  misgraded : misgraded list;
  (** Every entry, all of whose names resolve, whose grade cell is not
      borne out by its facts, in order. *)
}

val named : Entity_index.t -> area list -> Graded.Documentation.entity list
(** Every declaration the catalogue's names resolve to, in order, as
    {!render} resolves them: the facts whose grades it shows. *)

val candidates : area list -> string list
(** Every canonical name, in order and each once, that a name in the
    areas' fact cells could resolve to as {!render} resolves it, whatever
    the site: the name as written, or after a prefix of a name written
    before it in the same cell. Their last components are the last
    components of the names written. *)

val render : subjects:string list -> Entity_index.t -> grades:(Graded.Documentation.entity -> Graded.World.t list) ->
  Documentation_html.linker -> area list -> Html.t * report
(** The catalogue as HTML: within one block of class [catalogue], which a
    wide page sets in two columns, a section per area, [id]
    [results-AREA], linking the page of its subject where that is among
    [subjects], the subjects the site has pages for, and listing each
    result with links to its facts and the grades the kernel records for
    them, as [grades] gives them; and what it found wrong with the
    catalogue. *)

val outline : area list -> Html.t
(** Outline entries for the areas, linking their sections. *)

val anchor : string -> string
(** The stable section anchor used by the catalogue and its outline. *)
