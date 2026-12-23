(** Durable, theory-free input to library documentation rendering.

    Checking projects every value which requires a [Theory.t], a checked
    command, a proof observation, or a kernel theorem into this representation.
    A checker process can then write the value, exit, and leave a renderer
    process with only strings and small scalar metadata. *)

type theory = {
  name : string;
  path : string;
  source_path : string;
  results : int;
}
(** What the renderer needs of one theory: [path] and [source_path] identify
    its exact entries of {!page}, and [results] feeds the library tree. *)

module Bodies : sig
  type body
  (** Where one page body or asset lies in a store, and the digest it must
      have when read back. *)

  val length : body -> int
  (** How many bytes the body has. *)

  type writer

  val create : string -> writer
  (** Create the store at a path where nothing exists. *)

  val add : writer -> string -> body
  (** Append bytes. Several domains may add at once. Nothing is retained in
      memory beyond the returned location. *)

  val path : writer -> string

  val flush : writer -> unit
  (** Write out what has been added, so that {!read} finds it while the
      store is still being written. *)

  val close : writer -> unit
  (** Finish the store, raising what its last flush met. *)

  val abandon : writer -> unit
  (** Release a store that has already failed. *)

  val read : string -> body -> string
  (** The bytes of [body] in the store at a path. Several domains may read at
      once. Raise {!Publication_error.Failed} when they are missing or differ from their digest. *)
end
(** The bulk of a publication, kept on disk from the moment it is produced:
    a whole site does not fit in memory beside the checked library. *)

module Inserts : sig
  val marker : int -> Html.t
  (** The placeholder for the insert of this index in a page body: an HTML
      comment, which no escaped text or rendered documentation spells.
      Raise [Invalid_argument] for a negative index. *)

  val encode : (int * Html.t) list -> string
  (** The inserts of a page, by index, as stored. Raise [Invalid_argument]
      for a negative index. *)

  val fill : string -> string -> string
  (** [fill encoded body] replaces each marker of [body] by its insert in
      [encoded], and a marker with none by nothing. Raise {!Publication_error.Failed} for a
      malformed encoding or marker. *)
end
(** What a page shows that is decided only once every theory is frozen,
    such as the declarations using each declaration, kept apart from the
    page's body, which is stored as soon as its theory is frozen. *)

type search_entry = {
  kind : string;
  keyword : string;
  theory : string;
  name : string;
  href : string;
  tags : string list;
  grades : string list;
}
(** A plain-text row from which search shards are built, in its canonical
    output order. [name] is fully qualified, [tags] preserve registry order,
    and [grades] contains only the non-default grades the search UI displays. *)

type search = private { theory : string; count : int; rows : Bodies.body; texts : Bodies.body }
(** One theory's [count] search rows, all naming [theory], and their texts,
    both in the store: for each row, in order, its statement or type as
    plain text (empty where it has none) and its documentation's text. Rows
    and texts grow with the library, so each theory's go to the store as
    soon as it is frozen and stay on disk until the renderer writes the
    search files that hold them. *)

val search_of : Bodies.writer -> theory:string -> search_entry list -> (string * string) list -> search
(** Store a theory's rows and their texts, one for each row. Raise
    [Invalid_argument] for a row naming another theory, or texts that are
    not one for each row. *)

val search_rows : string -> search -> search_entry list
(** The rows of [search], in order, from the store at a path. Raise
    {!Publication_error.Failed} as {!Bodies.read} does, and when the rows are malformed or not
    [count] of them. *)

val search_texts : string -> search -> (string * string) list
(** The statement and prose of each row of [search], in order, from the
    store at a path. Raise {!Publication_error.Failed} as {!Bodies.read} does, and when the
    texts are malformed or not one for each row. *)

type page = {
  path : string;
  title : string;
  description : string;
  body : Bodies.body;
  inserts : Bodies.body option;
  outline : Bodies.body option;
  trail_html : string list;
  theory : string option;
}
(** An exact frozen page, including every theory and source page as well as
    subject, tag, grade, and library overview pages. [body] has already
    undergone all Theory-dependent source classification, signature printing,
    documentation resolution and link construction. Shared site chrome is
    deliberately left to the renderer. [inserts], where the page has
    markers ({!Inserts.marker}), is their encoded inserts. [outline], where
    the page has one, is the HTML of its table of contents. *)

val page_body : string -> page -> string
(** The body of a page in the store at a path, with its inserts filled
    in. Raise {!Publication_error.Failed} as {!Bodies.read} and {!Inserts.fill} do. *)

type asset = { path : string; body : Bodies.body }
(** Immutable external diagram or other publication input, captured before
    checking finishes. [body] may be binary. *)

type picture_occurrence = {
  page : string;
  ordinal : int;
  source_uri : string;
  fence_line : int;
  alt : string;
}

type picture = {
  key : string;
  tex : string;
  occurrences : picture_occurrence list;
}
(** One distinct TikZ source and every place which uses it. [key] is its
    stable digest. Every occurrence names its zero-based placeholder ordinal
    on the page and its own
    alternative text. SVG remains inline: no picture output path is implied.
    The renderer draws each picture once and can
    report a failure at every captured source fence without reopening a
    documentation block. *)

type misgraded = { names : string list; stated : string list; proved : string list }

type producer_report = {
  unresolved : string list;
  misgraded : misgraded list;
  unattributed : string list;
  tag_counts : (string * int) list;
  unknown_tags : (string * string) list;
  invalid_tags : (string * string * string) list;
}
(** Publication diagnostics which require checked catalogue, provenance, or
    tag data. The renderer combines these with its dangling-link and drawing
    report before deciding whether to install the staged site. *)

type t = {
  title : string;
  diagnostic_source : string;
  source_fingerprint : string;
  documentation_fingerprint : string;
  bodies : string;
  roots : string list;
  theories : theory list;
  search : search list;
  pages : page list;
  assets : asset list;
  pictures : picture list;
  indexed_declarations : int;
  producer_report : producer_report;
}

val validate : t -> unit
(** Reject negative positions and counts, unsafe or duplicate output paths,
    duplicate theory names or entity keys, and references to missing theories
    or entity keys. Output paths must be nonempty site-relative slash paths
    with no empty, dot, parent, NUL, or backslash component. Raises
    [Invalid_argument] with a stable diagnostic. *)

module Codec : sig
  type limits = {
    max_bytes : int;
    max_string_bytes : int;
    max_items : int;
  }

  val default_limits : limits
  (** The default permits a 4 GiB snapshot, 64 MiB individual strings and
      twenty million aggregate list members. All three limits are checked
      before allocation while reading and while writing. *)

  exception Error of { offset : int; message : string }

  val write_file : ?limits:limits -> string -> t -> unit
  (** Atomically write format version 9. The format is a fixed-order binary
      codec with explicit tags and lengths; it does not use [Marshal]. What
      every page needs comes first, then the pages, then each theory's
      search rows, so that {!Reader} can stream the last two. *)
end

module Reader : sig
  type file
  (** The open snapshot file a reader streams its pages and search rows
      from. *)

  type t = private {
    title : string;
    diagnostic_source : string;
    source_fingerprint : string;
    documentation_fingerprint : string;
    bodies : string;
    roots : string list;
    theories : theory list;
    assets : asset list;
    pictures : picture list;
    indexed_declarations : int;
    producer_report : producer_report;
    page_paths : string list;  (** Every page's path, in the snapshot's order. *)
    file : file;
  }
  (** A snapshot as a renderer reads it: everything a page may need, and
      the path of every page, in memory; the pages themselves and the search
      rows, which grow with the library, left in the file until they are
      read, one at a time. *)

  val with_file : ?limits:Codec.limits -> string -> (t -> 'a) -> 'a
  (** Apply the function to the snapshot written at a path, which stays
      open until it returns. The file is first checked against its digest,
      then read through once, within the limits, and validated as
      {!validate} does, keeping only what {!t} holds. Unsupported versions
      and malformed or truncated snapshots raise {!Codec.Error}. *)

  val pages : t -> page Seq.t
  (** The pages, in order, each read from the file as the sequence reaches
      it. Several sequences, and several domains forcing one, may read at
      once. Raise {!Codec.Error} for a file changed since it was opened, and
      after {!with_file} has returned. *)

  val searches : t -> search Seq.t
  (** Each theory's search rows, in order, read as {!pages} reads pages. *)
end
