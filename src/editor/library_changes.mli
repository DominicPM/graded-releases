(** What a library's dependants can see change between two versions of its
    sources: the theories removed, and in each theory kept, the
    declarations removed or restated and the re-exports dropped.

    Every theory of a library may be imported, so every theory is part of
    what it exports. The comparison reads the two versions' sources without
    checking them, as fast as they parse: a declaration is known by the
    names its command declares ({!Graded.Theory_document.declared_names})
    and stated by the text of that command up to its proofs, compared with
    its runs of white space collapsed. A command that declares no name,
    such as an instance or a notation, is known by that text alone.
    Changes inside proofs and documentation are not listed, and neither is
    a statement whose text is unchanged but whose meaning changed with what
    it imports; the theories whose files changed are counted. *)

type file = { path : string; digest : string; text : unit -> string }
(** A source file of a version, by its path relative to the library's root
    and its content's digest, with its text read on demand. *)

type declaration =
  | Removed of { name : string; before : string }
  | Restated of { name : string; before : string; after : string }

type theory = {
  theory : string;  (** The theory's name. *)
  declarations : declaration list;  (** In the order of the earlier version's commands. *)
  re_exports : string list;  (** The theories it publicly imported and no longer does. *)
  unreadable : string option;  (** Why a version of it could not be parsed, when one could not. *)
}

type t = {
  removed : string list;  (** The theories of the earlier version that the later lacks, by name. *)
  changed : theory list;  (** The theories kept whose exports changed, by name. *)
  added : int;  (** The theories the later version adds. *)
  edited : int;  (** The theories kept whose files changed but whose exports did not, by these rules. *)
}

val compare : before:file list -> after:file list -> t
(** The changes from the files of one version to those of another. Files
    that are no theory, such as the manifest, are passed over. *)

val markdown : name:string -> before:string -> after:string -> t -> string
(** The changes as a Markdown section headed by the library's [name],
    describing the versions as [before] and [after]: the removed theories,
    then each changed theory with its removed and restated declarations,
    each statement as a code block, and a closing count of the theories
    added and edited. *)
