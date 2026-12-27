(** Lock files: the exact prover and libraries a build of a library used.

    A build of a library root writes [library.lock] beside its
    [library.json]:
    {v
    {
      "library": "knots",
      "prover": {
        "release": "2026-12-27",
        "kernel": "…",
        "build": "…"
      },
      "libraries": [
        {
          "name": "mathematics",
          "root": "../graded/src/mathematics",
          "digest": "…",
          "commit": "…"
        }
      ]
    }
    v}
    [prover] gives the version ({!Graded.Release.version}), which for a
    development build is a development version, the identity of the trusted
    kernel and the identity of the whole build. [libraries] lists
    every library the current one requires, directly or not, requirements
    first: its name, its root (relative to the current library's root when
    the two share a directory below the file system's root), the
    {!digest} of its sources, and, when the root lies in a Git checkout with
    nothing beneath it changed, the commit checked out. The current library
    itself is named but has no digest, since it is what is being built.

    The text is a function of these values alone, with no time or machine
    in it beyond the roots. A locked build compares the prover and each
    library's name and digest; roots and commits are recorded for readers. *)

type prover = {
  release : string;  (** {!Graded.Release.version}. *)
  kernel : string;  (** {!Graded.Trusted_identity.digest}. *)
  build : string;  (** The digest of every source of the executable. *)
}

type library = {
  name : string;
  root : string;  (** Relative to the current library's root, or else absolute. *)
  digest : string;
  commit : string option;
}

type t = { current : string; prover : prover; libraries : library list }

val file : string
(** ["library.lock"], the lock file's name in a library's root. *)

val path : Library.t -> string
(** The lock file of the current library: {!file} in its root. *)

val digest : string -> string
(** The digest of a library's sources beneath this root: its manifest and
    every theory file at or beneath the paths its namespaces give, by their
    paths relative to the root, in byte order, each with the BLAKE2b-256
    digest of its content, digested together as hexadecimal BLAKE2b-256.
    Entries whose names begin with a dot, such as research state in
    [.graded], are skipped. Raises [Sys_error] for a file that cannot be
    read. *)

val sources : string -> (string * string) list
(** The files {!digest} covers beneath this root, by their paths relative
    to it, in byte order, each with the hexadecimal BLAKE2b-256 digest of
    its content. Raises [Sys_error] as {!digest} does. *)

val listing : (string * string) list -> string
(** The text {!digest} digests for these files: each path, a NUL byte, its
    content's digest and a newline. A library store keeps a library's
    sources as this text and their contents by digest
    ({!Library_store}). *)

val digest_of_listing : string -> string
(** The digest of a library whose {!listing} this is: the listing's
    hexadecimal BLAKE2b-256 digest, so that [digest root] is
    [digest_of_listing (listing (sources root))]. *)

val theories : string -> Graded.Theory_name.t list
(** The theories of the library at this root whose sources {!digest}
    covers, by name, sorted by their files' paths; a file whose path names
    no theory is left out. Raises [Sys_error] if the manifest cannot be
    read. *)

val of_libraries : prover:prover -> Library.t -> t
(** The lock of these resolved libraries, as a build with this prover
    records it, digesting each requirement's sources. *)

val render : t -> string
(** The lock's text: JSON with its members in a fixed order, indented by two
    spaces, ending in a newline. *)

val parse : path:string -> string -> (t, string) result
(** The lock this text gives, as the file at [path] would. An [Error] is a
    sentence naming the file and what is wrong with it. *)

val difference : locked:t -> t -> string option
(** How a build's lock differs from the [locked] one in what a locked build
    compares: the current library, the prover's release, kernel or build, a
    library's presence or digest. [None] when they agree. The sentence names
    the first difference found and both values. *)
