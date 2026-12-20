(** The structure a library's theories must have, read from their headers
    alone, so that it can be checked before any proof is.

    A library is a root directory that supplies the implicit prelude
    ({!Graded.Namespace.prelude}). Every directory below it has an owner,
    the theory named after the directory ([Sets/ZFC/Pairs/Pairs.grd] owns
    [Sets.ZFC.Pairs]), and the root, which has no name, is owned by the one
    theory it holds outside the prelude, the library's owner. An owner
    publicly imports exactly the directory's other theories and the owners
    of its subdirectories, in alphabetical order, and declares nothing
    else. A theory that was standalone before companions joined it
    keeps its name, and the new directory's owner exports it too. Only owners
    import publicly. A theory's header names it by its path, its imports
    exist, and the prelude imports nothing outside itself. In the whole
    library, imports form no cycle and every theory is reachable from the
    library's owner. The prover names no theory of the library: renaming the
    library's owner, like moving any other theory, needs no edit here. *)

type report = {
  theories : int;
  directories : int;
  reachable : int;  (** Theories reachable from the library's owner. *)
  errors : string list;  (** Every defect found, sorted, each naming the theory or directory at fault. *)
}

val analyse : (string * Graded.Theory_syntax.t) list -> report
(** The defects of a whole library, given each theory's name, as its path
    gives it, and its parsed header. *)

val audit : string -> report
(** {!analyse} the library beneath a root, parsing every physical source
    ({!Graded.Library_validation.source_files}); a source that does not parse
    is a defect too. *)

type tree = {
  theories : string -> string list;
      (** The theories directly in a directory, by dotted name; [""] is the root. *)
  directories : string -> string list;
      (** The subdirectories of a directory that hold a theory at any depth. *)
  exists : string -> bool;  (** Whether a theory exists. *)
  header : string -> (Graded.Theory_syntax.t, string) result;  (** A theory's parsed header. *)
}
(** A library as a local audit reads it, which may be one with an edit
    applied. *)

val disk : ?changes:(string * Graded.Theory_syntax.t option) list -> string -> tree
(** The library beneath a root as it will be once [changes] apply: each
    names a theory and its new header, or [None] for one removed. Dot entries
    and symbolic links are not part of it. *)

val is_library : string -> bool
(** Whether a root holds a library: it supplies the implicit prelude. *)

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
