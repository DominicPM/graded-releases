(** A file workspace maps hierarchical theory names to relative [.grd] paths.
    URI handling is explicit, including percent escapes and bounds on reads. *)
type t

val create : string -> t
(** A workspace rooted at this directory. The root keeps the path it is
    given, made absolute from the working directory, without [.] or [..]
    components: an editor that opened a folder through a symbolic link names
    its files by that path, so every theory's URI is formed from it. Whether
    a file lies beneath the root is decided by physical paths, with symbolic
    links resolved. Raises [Invalid_argument] with a fragment naming the root
    when it cannot be resolved or is not a directory. *)

val root : t -> string
(** The root as configured, made absolute, beneath which {!read} finds each
    theory. *)

val name_of_uri : t -> string -> Graded.Theory_name.t
(** Reject non-file URIs, traversal, files outside the configured root, other
    extensions and path components that are not uppercase names. The
    [Invalid_argument] message is a complete sentence for the user that ends
    with the naming rule and names the root. *)

val file : Graded.Theory_name.t -> string
(** A theory's file beneath the root, as [Demo/Example.grd]. *)

val relative : t -> string -> string
(** A URI as people read it beside this root: a theory file beneath the root
    by its {!file}, and any other URI as {!display} shows it. *)

val read_path : string -> (Graded.Source.t, string) result
(** The source of the file at a path, as version 0 with its [file:] URI. An
    unreadable, oversized or non-UTF-8 file is an [Error] naming the path. *)

val read : t -> Graded.Theory_name.t -> (Graded.Source.t, string) result
(** The disk source of a theory beneath the root, as version 0 with its
    [file:] URI. An unreadable, oversized or non-UTF-8 file is an [Error]
    naming the path. A file on disk has no version of its own: its
    {!digest} identifies it. *)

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
    must lie beneath the root: its nearest existing ancestor must resolve
    there. Returns the directories created, outermost first; on failure it
    removes those it created and re-raises. Raises {!Refusal.Refused} for a path
    outside the root, and [Unix.Unix_error] when a directory cannot be made. *)
