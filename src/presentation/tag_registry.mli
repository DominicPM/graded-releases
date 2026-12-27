(** The lists whose entries declarations may be tagged with.

    Like the {!Catalogue}, the registry is kept in the selected library
    catalogue Markdown: under a [## Tags] heading, a table whose header is
    [Tag | List | Title | Key | Link] has a row for each set. [Tag] is the
    set's name as a tag spells it, [#1000theorems:Q1188392] being in the set
    [1000theorems]; [List] is the list's short name, shown in badges;
    [Title] is the list's own name, which heads its page; [Key] is the kind
    of key its entries have, [wikidata], [catalogue], [ordinal] or [none]; and
    [Link] is the list's address. A set of kind [none] is not drawn from an
    external list: its tags take no key and its [Link] is written [-]. A tag whose set is not in the registry, or
    whose key is not of the set's kind, fails the site build. *)

type key_kind =
  | Wikidata  (** [Q] and decimal digits, such as [Q1188392]. *)
  | Catalogue  (** A Wikidata identifier with an optional uppercase-letter suffix, such as [Q1067156X]. *)
  | Ordinal  (** Decimal digits, such as [25]. *)
  | Keyless  (** No key: the set marks a declaration as a member and nothing more. *)

type set = {
  name : string;  (** As written in a tag, such as ["1000theorems"]. *)
  list : string;  (** The list's short name, such as ["1000+"]. *)
  title : string;  (** The list's own name, such as ["1000+ theorems"]. *)
  key_kind : key_kind;
  link : string;  (** The list's address. *)
}

type t = set list
(** In the order of the table. *)

exception Malformed of { line : int; message : string }
(** The metadata's Tags table is malformed: the line, from 1, of the row or
    table at fault, and what is wrong with it. *)

val parse : string -> t
(** The sets the selected Markdown registers: the rows of every
    [Tag | List | Title | Key | Link] table under a level-two [Tags] heading, in
    order. No table under the heading, or no such heading, is the empty registry.
    Raise {!Malformed} for a row whose key kind is not [wikidata],
    [catalogue], [ordinal] or [none], whose link is no [http:] or [https:]
    address (except [-] for a set of kind [none]),
    which every page showing a badge would carry, for a row without exactly
    five cells, and for
    a table under the heading with any other header: a registry that
    silently lost a set would report all its tags as unknown. *)

val find : t -> string -> set option

type problem =
  | Unknown_set  (** The tag's set is not in the registry. *)
  | Bad_key of string  (** The key is not of its set's kind; the reason. *)

val key_error : key_kind -> string -> string option
(** Why a key is not of the kind, if so. *)

val check : t -> Graded.Documentation.tag -> problem option
(** Why the tag cannot be accepted, if so. A tag without a key is accepted
    in any registered set. *)

val entry_href : set -> key:string -> string
(** Link to the entry in the external list. Where the catalogue repeats a
    row identifier, a text fragment selects the intended title. *)

val page : set -> string
(** The site page listing the set's declarations, [tags/NAME.html]. *)

val badges : t -> Graded.Documentation.tag list -> Html.t
(** The tags as HTML, [<span class="tags">] holding a badge per tag: the
    list's name linking its page on the site, and the key, if any, linking
    the entry in the list itself. A tag of no registered set is shown as
    written. Empty for no tags. *)
