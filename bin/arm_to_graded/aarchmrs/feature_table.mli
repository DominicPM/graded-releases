(** The feature table: every architecture feature and version that the Arm
    model names, with the Graded name of its field and accessor and the
    group whose record holds it.

    The table is a tab-separated file with one row per feature: the Arm name
    ([FEAT_LSE], [v8Ap1]), the Graded name ([lse], [armv8p1]), the group
    ([armv8p0], [versions], [unversioned]) and the source of the row
    ([both], [AARCHMRS] or [Sail 9.4]). An optional fifth column holds a
    curated description of the feature as a noun phrase, which the
    documentation appends as [Whether `FEAT_X` is implemented: phrase.] It is the single source of
    feature names for every generator of the Arm model. *)

(** One feature of the table. *)
type row = {
  arm : string;  (** The Arm name, such as [FEAT_LSE] or [v8Ap1]. *)
  graded : string;  (** The Graded name of the field and the accessor. *)
  group : string;  (** The group whose record holds the field. *)
  source : string;  (** Where the feature is declared. *)
  description : string option;  (** The curated noun phrase describing the feature, if any. *)
}

(** The rows of a table file, in file order. A malformed row, a repeated Arm
    or Graded name, or a Graded name that is not lower snake case fails with
    the file and line. *)
val load : string -> row list

(** The groups of the rows, in order of first appearance. *)
val groups : row list -> string list
