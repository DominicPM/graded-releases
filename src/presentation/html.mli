(** HTML for generated pages, escaped by construction.

    A value of {!t} is built only from markup written in this program
    ({!markup}, {!element}), text and attribute values escaped as they join
    it ({!text}, {!attribute}), numbers, and other values of {!t}. A string
    from a source, documentation, a printed term or the file system cannot
    become markup except through {!trusted}, whose few callers each say why
    their input is already HTML. *)

type t
(** A fragment of HTML. *)

val empty : t
(** No HTML. *)

val text : string -> t
(** Text content: [&], [<] and [>] escaped. *)

val attribute : string -> t
(** A double-quoted attribute value: also the double and single quotes. *)

val markup : (unit, unit, unit) format -> t
(** Markup written in this program, such as ["<li>"] or
    ["</p>\n"]: a string literal, typed as a format so that a computed
    string cannot be given. A [%] is written [%%]. *)

val int : int -> t
(** A number's decimal digits. *)

val ( ++ ) : t -> t -> t
(** The two fragments, one after the other. *)

val concat : ?separator:t -> t list -> t
(** The fragments in order, [separator] (by default {!empty}) between
    each two. *)

val element : ?attributes:(string * string) list -> string -> t -> t
(** [element ~attributes name content] is [<name a="v"...>content</name>],
    each attribute's value escaped as {!attribute} escapes it, in the order
    given. Raise [Invalid_argument] for a name or attribute name that is not
    a lower-case ASCII letter followed by letters, digits and hyphens. *)

val void : ?attributes:(string * string) list -> string -> t
(** [void ~attributes name] is the element without content or end tag, such
    as [<img src="..." alt="">], checked as {!element} checks it. *)

val trusted : string -> t
(** A string that is already HTML, inserted as it is. Its callers are the
    places where HTML enters from outside the page builders, each saying
    which: Markdown that Cmarkit's safe renderer wrote, which drops raw
    HTML ({!Documentation_html}); drawings that TeX made into SVG and the
    previews of author-written interactive figures ({!Site_content}); and
    HTML this program built and stored, read back from a store that checks
    its digests ({!Documentation_snapshot_site}, {!Fragment_cache}). *)

val reindent : ?at_line_start:bool -> ?indentation:int -> column:int -> t -> t
(** A fragment whose line breaks and spaces are text, as {!Source_html}
    writes a range of source, moved as a block: [indentation] (by default
    none) spaces before it, and up to [column] spaces dropped after each
    line break, and at its start if it is [at_line_start]. *)

val cut : t -> int -> t * t
(** [cut html offset] is the fragment before byte [offset] and the fragment
    from it. Raise [Invalid_argument] unless a tag begins at [offset] or
    ends just before it, or it is either end: no text or attribute value is
    divided. *)

val find : t -> (unit, unit, unit) format -> int option
(** The offset of the first occurrence of markup in a fragment. *)

val is_empty : t -> bool
(** Whether the fragment has no bytes. *)

val to_string : t -> string
(** The fragment's bytes, as a page or a store holds them. *)

type buffer
(** HTML being written, a fragment at a time. *)

val buffer : int -> buffer
(** An empty buffer of about the given initial capacity in bytes. *)

val add : buffer -> t -> unit
(** Append a fragment. *)

val add_text : buffer -> string -> int -> int -> unit
(** [add_text buffer text position length] appends the bytes of [text]
    from [position] for [length] bytes as {!text} escapes them, without an
    intermediate string. Raise [Invalid_argument] when they are not within
    [text]. *)

val contents : buffer -> t
(** What the buffer holds. *)

val length : buffer -> int
(** The number of bytes the buffer holds. *)

val contents_inserting : buffer -> int -> t -> t
(** What the buffer holds with a fragment inserted at a byte offset, copied
    once. Raise [Invalid_argument] for an offset that is not at a tag, as
    {!cut} requires. *)

val fragment : string -> string
(** A URL fragment or path component: every byte other than an unreserved
    ASCII character percent-encoded, so that browsers decode it back to the
    same UTF-8 text when they match an element's [id]. *)

val unescape : string -> string
(** Text or an attribute value as the browser reads it, for the entities
    {!text} and {!attribute} write. *)
