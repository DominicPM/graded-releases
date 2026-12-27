(** A file workspace maps hierarchical theory names to relative [.grd] paths.
    URI handling is explicit, including percent escapes and bounds on reads.

    A workspace whose root is a library's ({!Library}) also reads the roots of
    the libraries it requires: each theory beneath the root of the library
    that owns it. It names the files of all those roots, and writes only
    beneath its own and those of the libraries named writable with it: the
    other libraries' files are read-only in it. *)
type t

val create : string -> t
(** A workspace rooted at this directory. The root keeps the path it is
    given, made absolute from the working directory, without [.] or [..]
    components: an editor that opened a folder through a symbolic link names
    its files by that path, so every theory's URI is formed from it. Whether
    a file lies beneath the root is decided by physical paths, with symbolic
    links resolved. Raises [Invalid_argument] with a fragment naming the root
    when it cannot be resolved or is not a directory. *)

val planned : string -> t
(** A root, as {!create} makes one, that may not exist yet, as the root of a
    library an edit creates: its physical path is that of its nearest
    existing ancestor, with the missing components after it. Raises
    [Invalid_argument] as {!create} does when that ancestor cannot be
    resolved or is not a directory. *)

val with_libraries : ?writable:string list -> t -> current:string -> roots:(string * t) list ->
  owner:(Graded.Theory_name.t -> string option) -> t
(** This root as the root of the library [current], resolved with the
    libraries [roots], each named with its own root, [current]'s among them.
    [owner] names the library owning a theory, if any. {!read} finds each
    theory beneath its owner's root, {!name_of_uri} names the files of every
    root, and {!writable} and {!create_parents} refuse what lies outside
    [current] and the libraries named [writable], which may include one not
    yet among [roots], to be created. {!Library.resolve} makes such a
    workspace. Raises [Invalid_argument] when [current] is not among
    [roots]. *)

val set_libraries : ?writable:string list -> t -> roots:(string * t) list -> owner:(Graded.Theory_name.t -> string option) -> unit
(** Replace, in place, the libraries a workspace made by {!with_libraries}
    is resolved with, as after an edit changes a library's manifest or
    creates one: every holder of the workspace sees the new libraries. Raises
    [Invalid_argument] for another workspace, or when its library is not
    among [roots]. *)

val root : t -> string
(** The root as configured, made absolute, beneath which {!read} finds each
    theory, or with libraries each theory of its own library. *)

val library : t -> string option
(** The name of the library whose root this is, for a workspace made by
    {!with_libraries}. *)

val library_roots : t -> (string * string) list
(** Each resolved library's name and root ({!root}), this one's among them,
    for a workspace made by {!with_libraries}; none otherwise. *)

val library_owner : t -> Graded.Theory_name.t -> string option
(** The resolved library owning a theory, for a workspace made by
    {!with_libraries}; none otherwise. *)

val writable_libraries : t -> string list
(** The libraries whose theories may be written here, this root's first, for
    a workspace made by {!with_libraries}; none otherwise. *)

val name_of_uri : t -> string -> Graded.Theory_name.t
(** Reject non-file URIs, traversal, files outside the configured root, other
    extensions and path components that are not uppercase names. With
    libraries, a file beneath the root of any of them is named by its path
    beneath the deepest such root, and only if that root's library owns the
    name. The [Invalid_argument] message is a complete sentence for the user
    that ends with the naming rule and names the root. *)

val file : Graded.Theory_name.t -> string
(** A theory's file beneath the root, as [Demo/Example.grd]. *)

val relative : t -> string -> string
(** A URI as people read it beside this root: a theory file beneath the root
    by its {!file}, and any other URI as {!display} shows it. *)

val read_path : string -> (Graded.Source.t, string) result
(** The source of the file at a path, as version 0 with its [file:] URI. An
    unreadable, oversized or non-UTF-8 file is an [Error] naming the path. *)

val path : t -> Graded.Theory_name.t -> (string, string) result
(** The absolute path of the file {!read} reads for a theory: its {!file}
    beneath the root or, with libraries, beneath the root of the library
    owning it. A theory no library owns is an [Error] naming the libraries
    searched. *)

val read : t -> Graded.Theory_name.t -> (Graded.Source.t, string) result
(** The disk source of a theory at its {!path}, as version 0 with its
    [file:] URI. An unreadable, oversized or non-UTF-8 file is an [Error]
    naming the path. A file on disk has no version of its own: its
    {!digest} identifies it. *)

val writable : t -> Graded.Theory_name.t -> (unit, string) result
(** Whether a theory's file may be written here: always without libraries,
    and otherwise only for a theory of this root's own library or of another
    named writable ({!with_libraries}). The [Error] is a sentence naming the
    library that owns the theory, or saying that none does. *)

val readable : t -> Graded.Theory_name.t -> bool
(** Whether the disk source can be read by {!read}. Retains no source; suitable
    as a server-owned diagnostic resolver rather than a captured request reader. *)

val digest : string -> string
(** The content digest of a file's text, by which a file on disk is
    identified and compared: its BLAKE2b-256 hash, in hexadecimal. *)

val uri_of_path : string -> string
(** The [file:] URI of an absolute path, percent-encoding every byte other
    than ASCII letters, digits, [/], [-], [_], [.] and [~]. *)

val path_of_uri : string -> string
(** The absolute path of a [file:///] URI, decoding percent escapes one path
    component at a time. Raises [Invalid_argument] for another scheme, a
    query or fragment, a malformed escape, or an escape that decodes to a
    path separator or NUL. *)

val display : string -> string
(** A URI as people read it: a local file URI's path, and any other URI
    unchanged. *)

val state_directory : t -> string -> string
(** The directory [.graded/NAME] beneath the root, where research keeps what
    must outlive a server, created private to the user as needed. Raises
    {!Refusal.Refused} when it or [.graded] is not a directory the user owns, or is a
    symbolic link. *)

val create_parents : t -> string -> string list
(** Create the missing ancestor directories of this absolute file path, which
    must lie beneath the root or, with libraries, beneath the root of a
    library written here, which need not exist yet ({!planned}): the
    directory, its nearest existing ancestor resolved and the components it
    spells out after it, must lie beneath such a root, and not in the root of
    a library read but not written here, even one nested beneath it. Returns
    the directories created, outermost first; on failure it removes those it
    created and re-raises. Raises {!Refusal.Refused} for a path outside every
    such root or in the root of a library not written here, and
    [Unix.Unix_error] when a directory cannot be made. *)

val remove_empty_parents : t -> string -> string list * string
(** Remove the ancestor directories of this absolute file path that are left
    empty, walking upwards from the nearest one that exists. Each directory
    removed lies strictly beneath the innermost root that contains it, the
    root or with libraries a library's root, and that root must be one
    written here, as for {!create_parents}. The walk stops at the first
    directory that holds any entry, a dotfile included, that cannot be
    removed, that is a symbolic link, that is itself the root of any library,
    or whose innermost containing root is that of a library read but not
    written here; so no such root, nothing above the root, and nothing in a
    library only read is ever removed. Returns the directories removed,
    innermost first, as the path spells them, and the directory at which the
    walk stopped, which remains and records the removals. *)
