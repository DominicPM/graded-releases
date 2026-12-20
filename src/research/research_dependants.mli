(** Which theories beneath a root import a given theory, so that a proposed
    edit can be checked against the theories it could break. *)
type t
(** What each theory file imports, cached by the digest of its text and
    reused while its {!Research_observation.stamp} shows it unchanged. *)

val create : unit -> t

type index
(** The theory files beneath a root and the theories each imports, as one
    scan found them. *)

val index : ?poll:(unit -> unit) -> t -> root:string -> index
(** Scan the physical [root] for its theory files and what each imports.
    Imports are read from each file's tokens; hidden directories and symbolic
    links are not followed. A file whose stamp is
    {!Research_observation.unchanged} since it was last read keeps its cached
    imports, so a scan of an unchanged root reads no file; a settling or
    changed one is read again. A file or directory removed while the scan
    runs is left out. A file that changes while it is read makes the scan
    start again once; changing again, it refuses the scan with
    {!Tool_failure.Failed} [commit.import_index], marked retryable, as is a
    file removed while {!find} reads it. A file that cannot be fully scanned,
    or a needed directory or file that cannot be read, refuses it with the
    same code, not retryable. Reads are bounded by the document byte limit
    and invoke [poll] between chunks. Concurrent scans share a cancellable
    scan lock; removed paths leave the cache. *)

type dependant = {
  theory : Graded.Theory_name.t;
  imports_only : bool;
      (** Every command of the theory is an import or a heading
          ({!Graded.Theory_syntax.imports_only}); one that does not parse has
          commands. *)
}

val closure : index -> Graded.Theory_name.t list -> Graded.Theory_name.t list
(** The theories of the index that import any of the named theories,
    directly or through others, in name order and excluding the named ones.
    The closure passes through theories that only import, so a theory
    importing one is found too. A theory outside the prelude depends on the
    prelude, as the loader makes it, when the root has one. *)

val find : ?poll:(unit -> unit) -> t -> index -> Graded.Theory_name.t list -> dependant list
(** The {!closure}, with whether each theory only imports, which is parsed
    from its file and cached by its digest. *)

val importers : index -> Graded.Theory_name.t list -> Graded.Theory_name.t list
(** The theories of the index that import any of the named theories
    directly, in name order and excluding the named ones; a theory outside
    the prelude imports the prelude, as for {!closure}. *)

val linkers : index -> Graded.Theory_name.t list -> Graded.Theory_name.t list
(** The theories of the index whose documentation links to any of the named
    theories by [theory@] ({!Graded.Documentation.theory_links}), in name
    order and excluding the named ones. Such a link reads only the linked
    theory's header, so a theory may link to one it does not import. *)

val imports : t -> path:string -> digest:string -> string -> string list option
(** The theories a text, the content of the theory file at the physical
    [path] with this {!Workspace.digest}, names after [import], taken from the
    cache when it holds that text, or [None] when the text cannot be
    tokenised. The prelude a theory imports implicitly is not among them. *)
