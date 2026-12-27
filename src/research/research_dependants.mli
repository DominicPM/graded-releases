(** Which theories beneath a root import a given theory, so that a proposed
    edit can be checked against the theories it could break. *)
type t
(** What each theory file imports, cached by the digest of its text and
    reused while its {!Research_observation.stamp} shows it unchanged. *)

val create : unit -> t

type index
(** The theory files beneath some roots and the theories each imports, as
    one scan found them. *)

val index : ?poll:(unit -> unit) -> t -> roots:(string * (Graded.Theory_name.t -> bool)) list -> index
(** Scan the physical [roots] for their theory files and what each imports:
    each root names its files by their paths beneath it, and keeps those its
    predicate accepts, as the root of a library keeps the theories the
    library owns; a theory named by two roots is the first's, and a root
    that does not exist holds none.
    Imports are read from each file's tokens. Hidden entries are skipped;
    symbolic links to files and directories are followed, as the loader
    follows them when it reads a theory by its name, so a theory reached
    through a link is indexed under the name the link gives it, and a
    directory link to a directory the walk is already within is not
    followed again. The names one file has through links are aliases of one
    another: {!closure}, {!importers} and {!linkers} treat an edit to any of
    them as an edit to all, and {!closure} includes the other aliases, which
    are loaded again from the changed file. A directory whose stamp is
    {!Research_observation.unchanged} since it was last listed, and which
    holds no symbolic link, keeps its cached listing, so a scan of an
    unchanged root lists no directory. A file whose stamp is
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

val workspace_roots : Workspace.t -> (string * (Graded.Theory_name.t -> bool)) list
(** The physical roots whose theories a workspace reads, for {!index}: its
    root alone, or with libraries the root of each library it reads, its
    own first, each keeping the theories its library owns, so that the
    importers of a theory are found in every library the workspace reads. *)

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

val imported : index -> Graded.Theory_name.t -> string list
(** The theories a theory of the index names after [import], as the scan
    read them; none for a theory not in the index. The prelude a theory
    imports implicitly is not among them. *)

val located : index -> (Graded.Theory_name.t * string) list
(** Every theory of the index, with the root it was found beneath. *)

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
