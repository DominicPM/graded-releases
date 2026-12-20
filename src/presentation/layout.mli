(** The frame every generated page shares: its head and stylesheet; the site
    bar, with the library link, the breadcrumb, search and
    the switches for proofs and theme; a sidebar holding the page's contents
    and a tree of the library's theories; the footer; and the script. *)

val reserved_ids : string list
(** Identifiers reserved for the shared page frame. *)

type book = { title : string; navigation : Html.t }
(** A prose book's title and rendered chapter navigation. *)

val page : ?book:book -> path:string -> title:string -> ?description:string -> ?outline:Html.t -> ?trail:Html.t list ->
  ?theory:string -> Html.t -> Html.t
(** A complete document whose main column is the given HTML. [title] is
    the document's title as it stands for the site's front page,
    [index.html], and followed by [" · Graded"] on every other page. [path]
    is the page's own file, relative to the site; a page in a directory,
    such as a source page, is given a [<base>] at the site's root, so that
    every link on it is written as on any other page, and links within it
    name it by {!self}. [description], plain text, is what search engines and link
    previews show of the page, the library's own description when it is
    absent or empty. [outline] is the sidebar's table of contents; [trail] is the
    breadcrumb, an item each, shown in the site bar; [theory] is the theory
    the page presents, marked in the library tree. Declaration popups are
    loaded from the site's card assets, one for each page, when first
    requested. *)

val frame : ?book:book -> path:string -> title:string -> ?description:string -> ?outline:Html.t -> ?trail:Html.t list ->
  ?theory:string -> unit -> Html.t * Html.t
(** What {!page} puts before and after its main column, as it puts them:
    for writing a large page's main column between the two without
    joining them in memory. *)

val url_path : string -> string
(** Encode the components of a site-relative path for use in a URL. *)

val self : path:string -> string -> string
(** A link to an anchor of the page at [path], as that page writes it. *)

val breakable : string -> Html.t
(** A dotted name as HTML that a narrow screen may break after each dot. *)
