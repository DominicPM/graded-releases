(** Benchmark instances named by a corpus manifest ([bench/corpora/*.json]).

    The manifest records each archive's URL and SHA-256; [bench/fetch.py]
    places the verified, unpacked archive in
    [CACHE/CORPUS/NAME-SHA256PREFIX/files], where [CACHE] is
    [GRADED_BENCH_CACHE] or [~/.cache/graded-bench]. The files are untrusted
    data: they are only read by the benchmark readers. *)

type instance = {
  path : string;  (** The instance file. *)
  name : string;
      (** The instance's name in benchmark records, unique among the
          instances listed: its path relative to its archive's [files]
          directory, or for paths given directly, relative to the deepest
          directory that holds them all. Files given from one directory are
          named by their basenames. *)
  family : string;
      (** The archive's [family] field, else the archive it came from, or
          ["files"] for a path given directly. *)
  expected : string option;
      (** ["sat"] or ["unsat"] when the manifest or the file declares it. *)
}

val instances : extension:string -> ?families:string list -> ?limit:int -> string -> instance list
(** [instances ~extension ?families ?limit manifest] lists the files ending in
    [extension] of the manifest's fetched archives, restricted to the
    archives named or grouped by [families] when given, at most [limit] per
    archive, in sorted path order. An archive
    that has not been fetched is an error naming the fetch command. An
    archive's [status] field gives every instance's expected answer. *)

val of_paths : extension:string -> string list -> instance list
(** Instances given directly: files, or directories searched recursively for
    [extension], with no expected answer, named relative to the deepest
    directory holding every file and directory given. *)
