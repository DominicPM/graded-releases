(** Documentation comments. A run of [///] lines documents the item that
    follows it. Its text is CommonMark with cmarkit's extensions: [$…$] and
    [$$…$$] are mathematics in TeX notation, and a link whose label is a single
    code span, such as [[`append`]] or [[concatenation][`append`]], refers to a
    declaration by name. An optional kind prefix, as in [[`type@list`]],
    chooses between declarations that share a name. A fenced block whose
    info string begins [mermaid], [tikz] or [interactive] is a diagram ({!Diagram}), which
    checking validates.

    A paragraph made only of tags, conventionally the last, marks the
    declaration as a notable result: [#1000theorems:Q1188392] names a set and
    optionally a key in it; [#notable-result] names a set that takes no key. A set is lower-case ASCII letters, digits and
    hyphens; a key is letters, digits, dots, underscores and hyphens. Several
    tags may share a paragraph, separated by spaces. A tag paragraph is
    metadata, not text: {!parse} omits it. Elsewhere [#…] is ordinary text,
    as it is in code spans and fenced blocks, and a heading, whose hashes are
    followed by a space, is not a tag.

    Documentation is metadata. It never reaches the kernel, and resolving a
    reference establishes nothing about the entity it names. *)

type kind = Theory | Constant | Type | Class | Fact | Notation | Bundle | Locale | Interpretation | Module | Method | Mapping
  | Derivation  (** A registered derivation, under its own name or its class's. *)
  | Registration  (** A vocabulary registered for an automation handler, under the handler's name. *)
  | Reflection  (** A named checked procedure and its explicit quotation vocabulary. *)
  | Rule_set  (** A rule set, whose name denotes the facts registered in it. *)

val kind_name : kind -> string
(** The lowercase spelling used in reference prefixes and on the wire, such as
    ["constant"]. *)

val kind_of_name : string -> kind option

type entity = { kind : kind; name : Ident.t }
(** A documentable declaration: its kind and canonical name. *)

val theory_entity : Theory_name.t -> entity
(** A theory, as the declaration a documentation reference can name. *)

val named_theory : entity -> Theory_name.t option
(** The theory an entity is, or [None] for a declaration of any other kind. *)

val compare_entity : entity -> entity -> int
(** By kind, in the order of their declaration, then by the name as written
    ({!Ident.compare_spelling}). *)

module Entities : Map.S with type key = entity

type block
(** Consecutive documentation lines with their common indentation removed. *)

val block : Lexer.token list -> block
(** Join [Documentation] tokens in source order. One space after each
    marker is conventional and dropped; then the longest leading whitespace
    shared by every nonblank line is dropped, so indentation within the text,
    such as an indented code block, is relative to the least indented line.
    Blank lines become empty. Raise [Invalid_argument] on an empty list or a
    token of another kind. *)

val markdown : Source.t -> block
(** A standalone Markdown document, preserving its exact bytes and source
    positions, including empty documents and CRLF line endings. *)

val generated : uri:string -> string -> block
(** The block of Markdown a declaration generates for what it declares, as
    the eliminator of a datatype has: the lines of the text, as though each
    were written after a marker in a source of its own named [uri]. Raise
    [Invalid_argument] on an empty text. *)

val text : block -> string
(** The CommonMark source, lines joined by ["\n"]. *)

val has_content : block -> bool
(** Whether the block contains nonblank Markdown apart from metadata-only tag
    paragraphs. This does not judge the meaning or usefulness of its prose. *)

val span : block -> Source.range
(** From the first marker to the end of the last line. *)

val source_range : block -> int -> int -> Source.range
(** [source_range block first last] is the source extent of the text bytes
    [first] to [last] (exclusive). Across lines it includes the markers
    between them. *)

type reference = {
  label : Source.range;  (** The written label, backticks included. *)
  written : string;  (** The name as written, without kind prefix. *)
  kind : kind option;  (** The prefix, if any. *)
  target : entity option;  (** The declaration referred to, if exactly one. *)
}

type tag = {
  set : string;  (** The list the result belongs to, such as ["1000theorems"]. *)
  key : string option;  (** The entry within the list, such as a Wikidata identifier. *)
  range : Source.range;  (** The written tag, hash included. *)
}

val tag_to_string : tag -> string
(** The tag without its hash: ["1000theorems:Q1188392"], or the set alone. *)

type t
(** A block whose references have been resolved in the scope of the item it
    documents, and whose tags have been read. *)

val analyse : block -> resolve:(kind option -> Ident.t -> entity list) -> t * Diagnostic.t list
(** Resolve every reference. [resolve kind name] lists the declarations the
    name denotes in the documented item's scope, restricted to [kind] when
    given. A name with no declaration, or with several and no prefix to
    choose between them, has no target and is reported with a warning at the
    label. So is a prefix before [@] that names no kind, such as [theorem@],
    whose warning lists the kinds. Code spans and code blocks are text, never
    references. A word of
    a tag paragraph that is not a well-formed tag, and a tag that repeats an
    earlier one of the same block, is reported with a warning
    ([documentation.tag]) at the word; the repeat is dropped. TeX that prose
    would show as written is reported with a warning ([documentation.tex])
    where it is written: a command or environment outside mathematics, the
    delimiters [\(] and [\[], which documentation does not read, and a
    dollar sign that opens or closes no formula, as remains when a line of
    a formula begins a block. *)

val analysed : Diagnostic.t -> bool
(** Whether a diagnostic is one {!analyse} reports. Such warnings depend on
    the scope references are resolved in, so a checker recomputes them once
    every declaration they could name is known, rather than keeping them. *)

val diagram_errors : block -> Diagnostic.t list
(** An error ([documentation.diagram]) at each fenced diagram, as
    {!Diagram} describes them, whose text is malformed, in source order. *)

type external_figure = { path : string; range : Source.range }

val external_figures : block -> external_figure list
(** Syntactically valid external figure references, in source order. Does
    not read assets; the HTML publisher validates their filesystem paths. *)

val tikz_pictures : block -> (string * Source.range) list
(** Each TikZ picture's text, as {!Diagram.of_code_block} gives it, with the
    source extent of its fence, in source order. *)

val source : t -> block

val references : t -> reference list
(** In source order. *)

val tags : t -> tag list
(** In source order, without repeats. *)

type metadata = Text of string | Span of Source.range | Line of int * Source.range
  | Reference of int * reference | Tag of tag
val iter_metadata : ?poll:(unit -> unit) -> (metadata -> unit) -> t -> unit
(** Stream the exact text, block/line source map, located references with
    their targets, and tags, in that order. No list or source map is copied.
    Poll before every item; a bounded caller may stop by raising. Visitor
    exceptions propagate and no callback is retained. These are documentation
    observations only, never proof or registration authority. *)

val parse : t -> Cmarkit.Doc.t
(** The text as a CommonMark document, with extensions and locations, and
    without its tag paragraphs. Each
    link to a reference carries its reference under {!reference_key} in its
    label's metadata. *)

val reference_key : reference Cmarkit.Meta.key

val link_reference : Cmarkit.Inline.Link.t -> reference option
(** The reference a link of a {!parse}d document carries, if it is one. *)

val map_ranges : (Source.range -> Source.range) -> t -> t
(** Relocate every source range, as when an edit above moves the item. *)

val equal : t -> t -> bool
(** Same text, source extents ({!Source.same_extent}, at any version of the
    source), resolved targets and tags. *)

val write_entity : Image_codec.writer -> entity -> unit
(** Record a documented entity in a theory image. *)

val read_entity : Image_codec.reader -> entity
(** The entity {!write_entity} recorded. *)

val write : Image_codec.writer -> t -> unit
(** Record documentation, with its resolved references, in a theory image. *)

val read : Image_codec.reader -> t
(** The documentation {!write} recorded. *)

val theory_links : Lexer.token array -> string list
(** The theories that the explicit [theory@] links of the documentation
    among a theory's tokens name, as written, in name order and without
    repeats. Only a qualified name is a link to another theory. *)
