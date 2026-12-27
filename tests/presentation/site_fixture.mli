(** A documentation site produced as [graded_cli html] produces one: checked
    theories frozen into a documentation snapshot, which is then rendered and
    published. Tests and benchmarks reach that pipeline only through this
    module, so that a change to the snapshot's interface is made here alone. *)

type undrawn = Graded_presentation.Documentation_snapshot_site.undrawn = {
  page : string;
  location : (string * int) option;
  reason : string;
}

type misgraded = Graded_presentation.Documentation_snapshot.misgraded = {
  names : string list;
  stated : string list;
  proved : string list;
}

type report = Graded_presentation.Documentation_snapshot_site.report = {
  pages : int;
  declarations : int;
  dangling : (string * string) list;
  duplicate_ids : (string * string) list;
  pictures : int;
  undrawn : undrawn list;
  unresolved : string list;
  misgraded : misgraded list;
  unattributed : string list;
  tag_counts : (string * int) list;
  unknown_tags : (string * string) list;
  invalid_tags : (string * string * string) list;
}

val clean : report -> bool
(** Whether the publication found nothing wrong. *)

type frozen
(** Theories frozen for rendering, independent of the checked theories. *)

val freeze :
  ?jobs:int -> ?catalogue:Graded_presentation.Catalogue.area list -> ?tags:Graded_presentation.Tag_registry.t ->
  ?asset_root:(Graded.Theory_name.t -> string option) -> ?cache:Graded_presentation.Fragment_cache.t ->
  ?published:(Graded.Theory_name.t -> string option) -> ?early_roots:bool -> base:Graded.Theory.t ->
  roots:Graded.Theory_name.t list -> (Graded.Theory_name.t * Graded.Theory_document.Presentation.t) list -> frozen
(** Freeze the theories. The publication's source inventory is a private
    directory of its own, so that no fixture needs a library on disk.
    A theory's figures are read beneath the root [asset_root] gives for
    it, as {!Graded_presentation.Documentation_snapshot_extraction.start}
    says. Raises {!Graded_presentation.Figure_assets.Rejected} for an
    unacceptable figure asset. With a [cache], theories' pages are reused
    and stored as {!Graded_presentation.Documentation_snapshot_extraction.start}
    says, as are the theories another site [published].
    With [early_roots], the roots' pages are written as soon as every
    theory is added, before the rest of the snapshot, as [graded_cli html]
    writes them. *)

type summary = {
  page_count : int;
  theory_count : int;
  search_count : int;
  indexed_declarations : int;
  picture_alternatives : string list;  (** Each TikZ occurrence's alternative text, unescaped. *)
}

val summary : frozen -> summary
(** What was frozen, for tests of the freezing step itself. *)

val render :
  ?jobs:int -> ?draw:(string -> (string, Graded_presentation.Tikz.failure) result) -> ?accept:(report -> bool) ->
  output:string -> frozen -> report
(** Render the frozen theories and install them at [output] if [accept] (by
    default, always) takes the report. *)

val write :
  ?jobs:int -> ?draw:(string -> (string, Graded_presentation.Tikz.failure) result) ->
  ?catalogue:Graded_presentation.Catalogue.area list -> ?tags:Graded_presentation.Tag_registry.t ->
  ?asset_root:(Graded.Theory_name.t -> string option) -> ?cache:Graded_presentation.Fragment_cache.t -> ?published:(Graded.Theory_name.t -> string option) ->
  ?early_roots:bool -> ?accept:(report -> bool) ->
  base:Graded.Theory.t -> output:string ->
  roots:Graded.Theory_name.t list -> (Graded.Theory_name.t * Graded.Theory_document.Presentation.t) list -> report
(** {!freeze} followed by {!render}. *)

val files : string -> (string * string) list
(** Every file below a directory, by its path below it, in order, with its
    contents: what two renderings of one site are compared by. *)
