(** Remote caches: where builders publish the signed packs of libraries
    ({!Pack}) and from which other machines fetch them, so that a fresh
    checkout reads its dependencies' images rather than checking them.

    A remote cache is addressed by content. It holds files at fixed relative
    paths, each immutable once its name is known:
    - [packs/IDENTITY.grp], a published pack's index, named by its identity;
    - [packs/DIGEST.grs], a segment, named by the digest of its contents;
    - [keys/KEY], a {i key entry} naming the pack published for one exact
      set of inputs, the key ({!Theory_image.remote_key}).

    Nothing in it is trusted for being there. A key entry only chooses a
    pack, whose index must carry the signature of a builder this machine
    trusts and must name the library, sources and kernel being loaded, and
    whose segments must match the digests that index gives; that is
    {!Theory_image.fetch_remote}'s concern. This module only moves bytes.

    {b Backends.} A cache is either a directory, such as a mounted share,
    named by a path or a [file://] URL, or an HTTP(S) server, named by an
    [http://] or [https://] URL, which answers [GET] to read a file,
    [HEAD] to ask whether it is there and [PUT] to publish one. HTTP is
    spoken by [curl] ({!Helper_process}), with credentials, if any, from the
    user's [~/.netrc]. A transfer gives up when it cannot connect within 10
    seconds, or moves fewer than a kibibyte a second for 30 seconds.

    {b Files.} Everything fetched is streamed into a new file of a
    directory the caller owns, under a temporary name, then renamed into
    place, so that no reader sees part of a file and no file is held in
    memory. A file larger than the caller's bound is refused. Publishing
    into a directory writes each file, readable by everyone, under a
    temporary name and renames it into place, so that a reader never sees
    part of it either. *)

type t
(** A configured remote cache. *)

val variable : string
(** ["GRADED_REMOTE_CACHE"], the environment variable naming a remote cache
    when the command line names none. *)

val parse : string -> (t, string) result
(** The remote cache this text names: an [http://] or [https://] URL, a
    [file://] URL of an absolute path, or a path, which is made absolute
    against the working directory. [Error] says why the text names none. *)

val directory : string -> t
(** The cache in this directory, made absolute against the working
    directory, however its name reads. *)

val to_string : t -> string
(** The cache as a diagnostic names it: its URL, or its directory. *)

val key_path : string -> string
(** [keys/KEY], where the key entry of this hexadecimal key lies. *)

val pack_path : string -> string
(** [packs/FILE], where a published pack's index or segment of this file name lies. *)

type failure =
  | Absent  (** The cache does not hold the file. *)
  | Unreachable of string
      (** The cache could not be asked: the server cannot be reached or
          answered with an error, or the directory is missing. *)
  | Refused of string  (** The file is there but larger than its bound, or not a regular file. *)

val describe : failure -> string
(** A fragment saying what went wrong, for a diagnostic. *)

type request = { path : string; destination : string; max_bytes : int }
(** Fetch the file at the relative [path] into the new file [destination]
    of a directory the caller owns, refusing more than [max_bytes]. *)

val fetch : t -> request -> (unit, failure) result
(** Fetch one file. [destination] is written privately (mode [0600]) under
    a temporary name beside it and renamed into place only once the whole
    file has arrived within its bound; on failure nothing is left there. *)

val transfers : int
(** How many files {!fetch_all} fetches at once from an HTTP(S) cache: 4. *)

val fetch_all : t -> request list -> (unit, failure) result list
(** {!fetch} each request, at most {!transfers} at once, the results in the
    order of the requests. *)

val holds : t -> string -> (bool, failure) result
(** Whether the cache holds a file at this relative path. *)

val publish : t -> path:string -> source:string -> (unit, failure) result
(** Publish the local file [source] at the relative [path], creating the
    directories above it, and the cache itself, in a directory cache. *)
