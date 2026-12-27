(** Where each declaration of a set of checked theories is written: the page
    of the theory that declares it and, on that page, its command. Locations
    come from what each command reports declaring, so a name links exactly to
    the command that introduced it. *)

type t

type theory = private {
  name : Graded.Theory_name.t;
  results : int;  (** How many results it proves. *)
  summary : Html.t;
  (** The summary sentence of its documentation as HTML, its links opening
      popups, or empty. *)
}
(** What other pages show of a theory. It retains no document, checked
    command or executable theory, so the index of a whole library holds a
    location per declaration and a row per theory. *)

val create : ?published:(Graded.Theory_name.t -> string option) -> unit -> t
(** An index of no theory yet. Theories are declared as each is checked;
    any domain may read the index meanwhile, and sees every theory declared
    so far. [published] gives, for a theory whose pages another site
    publishes, as a required library's do, that site's address, to which
    a slash is added unless it ends in one; by default no theory is
    published elsewhere. Such a theory is indexed so that its declarations
    link to their pages there ({!href}), but it has no page here
    ({!theories}). *)

val commands : Graded.Theory_name.t -> Graded.Theory_document.Presentation.t ->
  (Graded.Theory_syntax.command * Graded.Theory_document.Presentation.result) list
(** Each command of a theory with its checked result. Raise
    [Invalid_argument], naming the theory, when they are not one for one. *)

val declare : t -> summarise:(t -> Graded.Theory_name.t -> Graded.Documentation.t -> Html.t) ->
  Graded.Theory_name.t -> Graded.Theory_document.Presentation.t -> unit
(** Index a theory's declarations, after those of every theory it imports:
    what its commands report declaring, and the notation nested in its
    bundle and locale commands. The first theory declared under a name is
    the one indexed, and a declaration reported twice keeps its first
    location. [summarise] writes the summary of the theory's documentation
    once its own declarations are located. Safe to call from several
    domains; one theory is declared at a time. *)

val build : ?published:(Graded.Theory_name.t -> string option) -> summarise:(t -> Graded.Theory_name.t -> Graded.Documentation.t -> Html.t) ->
  (Graded.Theory_name.t * Graded.Theory_document.Presentation.t) list -> t
(** Declare each theory in the order given, every import before its
    importers. *)

val page : Graded.Theory_name.t -> string
(** The file a theory's page is written to, such as [Data.List.Basic.html]. *)

val source_page : Graded.Theory_name.t -> string
(** The file a theory's highlighted source is written to, such as
    [source/Data.List.Basic.html]. *)

val source_line : Graded.Theory_syntax.command -> int
(** The one-based line where a command begins on its source page: the first
    line of its documentation, where it has any, else of the command. *)

val key : Graded.Documentation.entity -> string
(** A declaration's anchor on its page and its key among a page's popups:
    its kind and canonical name, as in [constant:Data.List.Basic.map]. *)

val command : t -> Graded.Documentation.entity -> (Graded.Theory_name.t * int) option
(** The declaring theory and the zero-based index of the declaring command;
    for a fact, definition, bundle or notation an interpretation transported,
    those of the interpretation, or of the locale whose parent it is; [None]
    for a theory itself and for a declaration of no indexed theory, such as
    one of the logic's own or the bootstrap's. *)

val interpretation : t -> Graded.Documentation.entity -> Graded.Documentation.entity option
(** The interpretation, or locale parent, that transported a declaration
    which no command declares itself; [None] for any other declaration. *)

val owner : t -> Graded.Documentation.entity -> Graded.Theory_name.t option
(** The theory whose page holds the declaration itself: the theory whose
    command declares it, or an indexed theory itself; [None] for what an
    interpretation transported and for a declaration of no indexed theory. *)

val declarations : t -> Graded.Theory_name.t -> Graded.Documentation.entity list
(** Every declaration the theory owns, other than the theory itself, in
    entity order: what its commands report declaring and the notation nested
    in its bundle and locale commands. *)

val declared_at : t -> Graded.Theory_name.t -> int -> Graded.Documentation.entity list
(** Every indexed declaration written by this zero-based command, including
    notation nested inside a bundle or locale command. *)

val href : t -> Graded.Documentation.entity -> string option
(** The link to a declaration, or to the top of a theory's page; for what
    an interpretation transported, the link to the interpretation; [None]
    for a declaration no indexed theory writes, such as one built into the
    logic. The page of a theory {!published} elsewhere is beneath that
    site's address, at the path a page has here. *)

val published : t -> Graded.Theory_name.t -> string option
(** The address, ending in a slash, of the site publishing a theory's
    pages instead of this one, if another does. *)

val elsewhere : string -> bool
(** Whether a link {!href} gave leads to another site: only such a link's
    page holds a slash, since a page here is named by its theory alone.
    A popup, which reads this site's cards, is not opened from it. *)

val entity : Graded.Documentation.kind -> string -> Graded.Documentation.entity option
(** The declaration of this kind and canonical name; [None] for a name that
    is not an identifier, such as the logic's own [=], which no theory
    declares. *)

val type_entity : t -> string -> Graded.Documentation.entity option
(** The declaration a type constructor's canonical name denotes: the class of
    that name where a theory declares one, which shadows the type, and
    otherwise the type. *)

val theories : t -> theory list
(** The indexed theories with pages here, in name order: those
    {!published} elsewhere are left out. *)

val theory : t -> Graded.Theory_name.t -> theory option
(** The indexed theory of this name. *)

val entities : t -> (Graded.Documentation.entity * Graded.Theory_name.t) list
(** Every indexed declaration and the theory that declares it. *)

val duplicate_locations : t -> (Graded.Documentation.entity * (Graded.Theory_name.t * int)) list
(** The chosen locations, in entity order, of declarations that more than one
    indexed theory reported. The order theories finish can determine these
    locations even if all source files are unchanged. *)

val shown : Graded.Theory_syntax.node -> bool
(** Whether a theory's page shows a command: definitions, results and the
    locales they live in. Imports, notation, attribute declarations, scopes,
    bundles, embedded modules, methods and notepads shape how a theory is
    written, not what it says, and keep only their anchors. *)

type role = Definition | Result

val role : Graded.Theory_syntax.node -> role option
(** What a command a theory's page shows counts as: a result, a statement
    the theory proves; a definition, which introduces a type, a constant or
    a class instance, though checking it proves the facts that characterise
    it; [None] for anything else, such as a locale or an interpretation. *)

val primary : Graded.Theory_syntax.command -> Graded.Documentation.entity list -> Graded.Documentation.entity option
(** Of what a command declared, the declaration it is named by: one whose
    name is the first word after the keyword on the command's first line to
    name any, such as
    the type [flag] of [data flag] rather than its induction rule, preferring
    a locale, then a class, a type, a constant and a fact; failing a name,
    the first of these kinds declared. *)

val locale_header : Graded.Theory_syntax.command -> Graded.Source.range option
(** A locale command's declaration up to its body: its name, parents, fixed
    variables and assumptions, without the [where] that opens the body. *)
