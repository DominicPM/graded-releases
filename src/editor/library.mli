(** Libraries: units of theories with their own source root, built on the
    libraries they require.

    A library's root holds a manifest, [library.json]:
    {v
    { "name": "knots",
      "requires": ["mathematics"],
      "namespaces": ["Knots"] }
    v}
    [name] is a lower-case identifier, possibly hyphenated, such as
    [mathematics] or [aarch64-logic]. [requires] names the libraries whose
    theories this one's may import. [namespaces] are the qualified-name
    prefixes whose theories it owns. A theory belongs to the library owning
    the longest prefix of its name, so a library may own a namespace nested in
    another's, as [Language.Sail] is nested in [Language]. Its file lies
    beneath that library's root at the path its name gives, as in a single
    root ({!Workspace.file}).

    A manifest may also say where the library's documentation is
    published, as ["documentation": "https://example.org/knots/"]: the
    documentation sites of libraries requiring it then link its
    declarations there rather than publishing its pages again.

    A manifest may also pin the Graded release the library needs, as
    ["prover": "2026-12-27"]: then only a prover of exactly that release
    ({!Graded.Release.version}) resolves it, and no development build does.
    A pin naming a development version, such as ["2026-12-27-dev"], is
    refused as malformed: such a version names every build between two
    releases, and so would pin nothing that could be reproduced. The
    repository's own libraries carry no pin, since they move with the
    prover; the release is the one version of the prover and of every
    library of the repository.

    A library's theories import only theories of their own library and of the
    libraries it requires directly. Requirements are not transitive, just as
    theory imports are not: a library that imports from [mathematics] while
    also requiring [sail] lists both. The requirement graph must be acyclic.
    These rules make each library a unit that can be checked, cached and
    distributed above its requirements, and keep a library from seeing the
    libraries built on it. *)

type manifest = private {
  name : string;
  requires : string list;
  namespaces : Graded.Theory_name.t list;
  prover : string option;  (** The release the library pins, if any. *)
  documentation : string option;
  (** Where the library's documentation site is published, if it says: the
      address its theories' pages lie beneath, which the documentation of
      the libraries built on it links to. *)
}

val manifest_file : string
(** ["library.json"], the manifest's name in a library's root. *)

val parse_manifest : path:string -> string -> (manifest, string) result
(** The manifest this text gives, as the file at [path] would. An [Error] is
    a sentence naming the file and what is wrong with it: malformed text, an
    invalid name, a duplicate requirement, a library requiring itself, a
    namespace that is not a theory name or is listed twice, or a pinned
    prover that is not a release identifier, a development version
    included. *)

val read_manifest : string -> (manifest, string) result
(** The manifest in this root, as {!parse_manifest} reads its text; a file
    that cannot be read is an [Error] too. *)

type t
(** A library with its requirements resolved, directly and indirectly:
    each with its manifest and root. *)

val offered : string -> string list
(** The library roots an entry of a search path offers: the entry itself
    when it holds a manifest, and otherwise its immediate subdirectories
    that do, in order of name, other than those whose names begin with a
    dot, such as a fetch's temporary directories. *)

val check_pin : prover:string -> manifest -> (unit, string) result
(** Whether a prover of version [prover] ({!Graded.Release.version}) may
    check the library: one that pins no release may always be, and one that
    pins a release only by a prover of exactly that release, never by a
    development build. The [Error] names the library, both versions and
    the remedy. *)

val resolve : search:string list -> string -> (t, string) result
(** The library at this root, with every library it requires found on
    [search]. An entry of [search] is either a library root, holding a
    manifest, or a directory whose immediate subdirectories may be library
    roots; entries are tried in order and the first library of a name wins,
    except that two libraries of one name in the same entry are refused as
    ambiguous. The root itself is always found first. Refused when a
    requirement is not found, requirements form a cycle, two resolved
    libraries own the same namespace, or a resolved library's pin refuses
    this prover ({!check_pin}). *)

val span : search:string list -> writable:string list -> string -> (t, string) result
(** The library at this root, as {!resolve} finds it, together with every
    library an entry of [search] offers, each with its requirements: a
    workspace over every library of a repository, as a session that moves
    theories between libraries needs. Its {!workspace} writes the root's
    library and the libraries named [writable], which need not exist yet:
    an edit may create one ({!propose}). Refused as {!resolve} refuses, when
    a library offered is ambiguous within an entry or any two own one
    namespace, and for a [writable] name that is not a library name. *)

val propose : t -> (string * string) list -> (t, string) result
(** The libraries as they would be with these manifests, each given by its
    root and its text: a replacement of the manifest of a library written
    here ({!writable}), which keeps its name, or the manifest of a new
    library written here, whose root, which need not exist, lies directly in
    a directory of the search path and holds no library yet. The result is
    resolved as {!span} or {!resolve} resolved [t], with every requirement
    found and acyclic and no namespace owned twice; its {!workspace} is a
    new one, so [t] is unchanged until it {!adopt}s the result. An [Error]
    is a sentence naming the manifest and what is wrong with it. *)

val adopt : t -> t -> unit
(** Make [t]'s libraries, and those its {!workspace} reads and writes, those
    of a {!propose}d set, in place: every holder of [t] or its workspace sees
    them. Raises [Invalid_argument] for a set of another current library. *)

val refresh : t -> (unit, string) result
(** Resolve [t]'s libraries again from disk, as {!span} or {!resolve} found
    them, and make them [t]'s in place, as {!adopt} does; on an [Error], as
    when a manifest on disk is malformed, [t] is unchanged. *)

val writable : t -> string list
(** The libraries whose theories [t]'s {!workspace} writes: the current
    library, then those named writable with it ({!span}). *)

val current : t -> manifest
(** The library [resolve] was given. *)

val libraries : t -> manifest list
(** Every resolved library, requirements before the libraries requiring
    them, ending with {!current}. *)

val root : t -> string -> string
(** The workspace root of a resolved library, by name. Raises [Not_found]
    for a name not resolved. *)

val workspace : t -> Workspace.t
(** The current library's workspace ({!Workspace.with_libraries}): it reads
    each theory from the root of the library owning it, names the files of
    every resolved library's root, and writes only beneath the roots of the
    {!writable} libraries. The workspace follows [t] when it {!adopt}s other
    libraries or {!refresh}es. *)

val owner : t -> Graded.Theory_name.t -> manifest option
(** The resolved library owning the longest prefix of this theory's name, if
    any owns one. Like every query of [t], it reads [t]'s libraries as they
    are when it is asked, which {!adopt} and {!refresh} change. *)

val read : t -> Graded.Theory_name.t -> (Graded.Source.t, string) result
(** The disk source of a theory from its owner's root: {!Workspace.read} of
    {!workspace}.
    A theory no resolved library owns is an [Error] that names the
    libraries searched. *)

val admits : t -> importer:Graded.Theory_name.t -> Graded.Theory_name.t -> (unit, string) result
(** Whether a theory may import another: both must have an owner, and the
    imported theory's must be the importer's or one it requires directly.
    The [Error] is a sentence naming both libraries and, when the import
    would be allowed by a requirement, the requirement to add. *)

(** Every library of a search path read as one set, none of them current:
    for reading theories across all of them, as the tests of a repository
    holding several libraries do, and a documentation site spanning them
    does with each theory's own boundaries ({!Collection.admits}). The
    commands that check a library resolve it with {!resolve} and apply its
    boundaries. *)
module Collection : sig
  type t

  val gather : search:string list -> (t, string) result
  (** Every library that an entry of [search] offers, as {!resolve} reads
      the entries, the first of each name, each with its requirements found
      on [search]. Refused when a manifest is malformed, a library is
      ambiguous within an entry, any library would be refused by {!resolve},
      or two of the libraries gathered own the same namespace. *)

  val libraries : t -> manifest list
  (** The libraries gathered, each after its requirements. *)

  val library_root : t -> string -> string option
  (** The root of a library gathered, by name; none for a name not
      gathered. *)

  val root : t -> Graded.Theory_name.t -> string option
  (** The root of the library owning the longest prefix of this theory's
      name, beneath which the theory lies at the path its name gives; none
      when no library owns one. *)

  val read : t -> Graded.Theory_name.t -> (Graded.Source.t, string) result
  (** The disk source of a theory from its owner's root. A theory that no
      library owns is an [Error] naming the libraries gathered. *)

  val admits : t -> importer:Graded.Theory_name.t -> Graded.Theory_name.t -> (unit, string) result
  (** Whether a theory may import another, as {!Library.admits} decides it
      in the library owning the importer: each theory of the collection is
      admitted as its own library's, so that a check across the collection
      gives every theory the verdict its own library's check gives it, as
      long as no file lies beneath a root whose library does not own it. *)
end
