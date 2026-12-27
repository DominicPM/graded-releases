(** Library stores: published releases of libraries, from which a library's
    requirements are fetched.

    A library store is a directory, or an HTTP(S) server serving one,
    holding a marker file [graded-library-store], and beneath it:
    {v
    objects/ab/ab12…                  each source file, named by its digest
    libraries/knots/<digest>.sources  the listing of a library's sources
    libraries/knots/releases/<version>  the digest a release names
    packs/                            published packs, as a shared image store holds them
    keys/                             key entries naming packs, as a remote cache holds them
    v}
    A library's sources are kept as their {!Library_lock.listing}: each
    file's path relative to the library's root and the BLAKE2b-256 digest
    of its content, whose own digest is the library's digest, as its lock
    file records it. Each file's content is kept once, in [objects], named
    by its digest. A release record names, for one version of the prover
    ({!Graded.Release.version}), the digest of the library's sources
    published for it; the libraries of the repository share the prover's
    version, as other libraries built for that release do. A release's
    record is never changed once written; a development version's is
    replaced by each publication.

    Nothing in a store is trusted: every listing is checked against the
    digest that names it, and every file against the digest its listing
    gives, before anything is written outside the store. Packs keep their
    own format and signatures ({!Graded.Pack}): a store is also a shared
    image store's [packs] directory, into which [graded_cli share --pack]
    publishes, and a remote cache ({!Graded.Remote_cache}), into which
    [graded_cli share --remote] publishes a pack under its key.

    A store a server serves is read with [GET] through
    {!Graded.Remote_cache}: each file is fetched into a private mirror
    directory, made when first needed and removed when the process exits,
    a library's sources at most {!Graded.Remote_cache.transfers} at once.
    A listing or a source file that does not match its digest is fetched
    once more before it is refused. Only a store in a directory is
    published into.

    A library's fetched requirements lie in its root at
    [.graded/libraries/NAME], which the library path searches
    ({!fetched}). *)

type t
(** A library store that has been opened. *)

val marker : string
(** ["graded-library-store"], the marker file of a store's directory. *)

val fetched : string -> string
(** The directory beneath a library's root holding the libraries fetched
    for it, each in a directory of its name: [.graded/libraries]. *)

val open_store : string -> (t, string) result
(** The store at this [http://] or [https://] URL, or in this directory,
    which must hold the {!marker} of this store format. The [Error] names
    the store and what is wrong, or why the server could not be asked. *)

val location : t -> string
(** The store's directory, as an absolute path, or its URL. *)

val packs : t -> string option
(** The directory of published packs of a store in a directory; [None] for
    a served store, whose packs are found by their keys ({!cache}). *)

val cache : t -> Graded.Remote_cache.t
(** The store read as a remote cache, whose packs are found by their keys. *)

type release = New | Unchanged | Replaced of string  (** The digest it named before. *)

type publication = {
  name : string;
  version : string;
  digest : string;  (** The digest of the library's sources. *)
  written : int;  (** Source files written into [objects]. *)
  present : int;  (** Source files [objects] already held. *)
  release : release;  (** What became of the release's record. *)
}

val publish : root:string -> version:string -> string -> (publication, string) result
(** [publish ~root ~version destination] publishes the sources of the
    library at [root] into the store at [destination], creating it if
    absent, and records them as its release [version]. Files are written
    readable by everyone, each by atomic rename, the release record last.
    Refused when [destination] is a URL, the root holds no valid manifest,
    [destination] is not a store, a file changes while it is published, or
    [version] is a release whose record names other sources. *)

val release : t -> name:string -> version:string -> (string option, string) result
(** The digest of the sources that the store's record of a library's
    release names, if it has one. *)

type entry = {
  store : t;  (** The store holding the entry. *)
  name : string;
  digest : string;
  manifest : Library.manifest;
  sources : (string * string) list;  (** Each file, by its path relative to the library's root, with its content's digest. *)
}
(** A library's sources, as a store lists them. *)

val entry : t -> name:string -> digest:string -> (entry option, string) result
(** The library's sources of this digest, if the store holds them: their
    listing, checked against the digest, with every path a manifest or a
    theory file beneath the root, and the manifest it lists, which must
    name the library. *)

val resolve : stores:t list -> version:string -> locked:(string -> string option) -> Library.manifest -> (entry list, string) result
(** Every library this manifest requires, directly or not, requirements
    first, each found in the first of [stores] that holds it: at the digest
    [locked] gives its name, or else at the digest its release [version]
    names. Refused when a requirement is not found, its listing does not
    match its digest, its manifest pins another prover
    ({!Library.check_pin}) or the requirements form a cycle. The [Error] is
    a sentence naming the library, the version or digest sought and the
    stores searched. *)

val contents : entry -> digest:string -> (string, string) result
(** The content of one of the entry's files, by the digest its listing
    gives it, checked against that digest. *)

type placement = Placed | Present  (** Already there, with the same digest. *)

val place : entry -> destination:string -> (placement, string) result
(** Write the library's sources into the directory [destination], in
    place of what is there unless it already holds sources of the entry's
    digest. They are written beneath a temporary directory beside it, each
    file checked against its digest, the whole checked against the
    library's digest, and then renamed into place. The [Error] names the
    file or digest that did not match, or the served store that could not
    be reached. *)
