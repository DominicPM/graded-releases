(** The structure a library's theories must have, read from their headers
    alone, so that it can be checked before any proof is.

    Every directory a library governs has an owner, the theory named after
    the directory ([Sets/ZFC/Pairs/Pairs.grd] owns [Sets.ZFC.Pairs]). A
    library governs the directories at or below its namespaces ({!Library})
    and, when it supplies the implicit prelude ({!Graded.Namespace.prelude}),
    its root, which has no name and is owned by the one theory it holds
    outside the prelude, the library's owner. A root without a manifest is a
    library owning every name and supplying the prelude. An owner publicly
    imports exactly the directory's other theories and the owners of its
    subdirectories, in alphabetical order, and declares nothing else; the
    directory's contents are those of every library it is resolved with, so
    that a namespace's owner re-exports the subtrees nested in it that a
    required library owns. A theory that was standalone before companions
    joined it keeps its name, and the new directory's owner exports it too.
    Only owners import publicly. A theory's header names it by its path, its
    imports exist and its library admits them, and the prelude imports
    nothing outside itself. In the whole library, imports form no cycle and
    every theory is reachable from the library's owner, or, when it does
    not govern its root, from the owners of its namespaces. The prover names
    no theory of the library: renaming the library's owner, like moving any
    other theory, needs no edit here. *)

type report = {
  theories : int;
  directories : int;
  reachable : int;  (** Theories reachable from the library's owner or its namespaces' owners. *)
  errors : string list;  (** Every defect found, sorted, each naming the theory or directory at fault. *)
}

val analyse : (string * Graded.Theory_syntax.t) list -> report
(** The defects of a whole root without a manifest, given each theory's
    name, as its path gives it, and its parsed header. *)

val audit : ?search:string list -> string -> report
(** The defects of the library beneath a root, parsing every physical source
    ({!Graded.Library_validation.source_files}); a source that does not parse
    is a defect too. A root holding a manifest is audited as that library,
    resolved with its requirements on [search] ({!Library.resolve}; by
    default the directory holding the root): a theory beneath it that
    another library or none owns, a namespace that owns no theory, an
    import the library does not admit, and a library that cannot be
    resolved, are defects. The requirements' own theories are read only
    where a directory of this library holds their subtrees. *)

type tree = {
  theories : string -> string list;
      (** The theories directly in a directory, by dotted name, across the
          libraries resolved; [""] is the root. *)
  directories : string -> string list;
      (** The subdirectories of a directory that hold a theory at any depth. *)
  exists : string -> bool;  (** Whether a theory exists in the root of the library owning it. *)
  header : string -> (Graded.Theory_syntax.t, string) result;  (** A theory's parsed header. *)
  governs : string -> bool;  (** Whether the library governs a directory, which then needs an owner. *)
  belongs : string -> bool;  (** Whether a theory is the library's own. *)
  owned : string -> bool;  (** Whether a library resolved with it owns a name. *)
}
(** A library as a local audit reads it, which may be one with an edit
    applied, with the libraries it is resolved with. *)

val disk : ?changes:(string * Graded.Theory_syntax.t option) list -> Workspace.t -> tree
(** The library of a workspace as it will be once [changes] apply: each
    names a theory and its new header, or [None] for one removed, and
    applies to the root of the library that owns the theory. A workspace
    made by {!Library.resolve} is that library, seeing the roots of its
    requirements; any other is its root alone, taking every change. Dot
    entries and symbolic links are not part of it. *)

val view : ?library:string -> ?changes:(string * Graded.Theory_syntax.t option) list -> Library.t -> tree
(** {!disk} of a set of libraries itself, which may be one
    {!Library.propose}d, whose roots may not exist yet, as the [library]
    named, by default the current one, governs it: each change applies to
    the root of the library owning its theory, so that a theory moved to
    another library's root is named by the library it moves to. Every
    library of the set owns its theories, so a file left beneath a root
    whose library no longer owns it is not part of that root's listing. *)

val audit_library : ?library:string -> ?changes:(string * Graded.Theory_syntax.t option) list -> Library.t -> report
(** {!audit} of the [library] named, by default the current one, of a set of
    libraries, which may be one {!Library.propose}d, as it will be once
    [changes] apply, as {!view} applies them: the theories beneath its root,
    other than those changed, are parsed from disk, and those changed that
    it owns are taken from their headers. A library proposed with a root
    that does not exist yet holds only the theories changes give it. *)

val owners : Library.t -> string list
(** The theories every theory of a library is reachable from once its
    wiring is complete, as {!audit} checks it: the library's owner when it
    governs its root, and otherwise the owners of its namespaces that
    exist. Documenting them documents the whole library. *)

val is_library : Workspace.t -> bool
(** Whether a workspace holds a library: it was resolved from a manifest,
    or its root supplies the implicit prelude. *)

val conventions : tree -> string list -> string list
(** The library's naming and placement conventions broken at the named
    theories, sorted: several theories of one directory other than its
    owner beginning with the same word of their file names, a subject prefix
    that wants a subject directory ([InjectionFormula] and
    [InjectionSemantics]); a directory holding one theory and no subdirectory;
    a theory other than an owner importing a directory's owner, which hides
    what it uses; and a name declared by a named theory with a component
    abbreviating an operation word ({!Graded.Word_conventions.abbreviation})
    or spelt the American way ({!Graded.Word_conventions.british}), unless
    the declaration is exempted from documentation, as generated material
    named after its external source is. *)

val audit_change : before:tree -> after:tree -> string list -> string list
(** The defects that changing the named theories, by editing, adding,
    moving or removing them, introduces or leaves in place where it acts,
    in the library [after] the change: those of each named theory that
    exists, and those of the owner of each directory containing one, and of
    each further ancestor's while the directory below it appears or
    disappears. A defect elsewhere, which the change cannot have caused, is
    not reported. When every directory's owner is complete, every theory is
    reachable; cycles are left to checking, which refuses them. A convention
    ({!conventions}) the named theories break after the change and did not
    before is a defect too, other than a directory holding one theory, since
    a new subject directory begins with its first theory; matched for a name or an import by what it
    concerns rather than the theory holding it, so that moving a theory does
    not make its existing findings new. *)
