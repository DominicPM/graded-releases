(** Publish a library site from a durable, theory-free documentation snapshot. *)

type undrawn = {
  page : string;
  location : (string * int) option;
  reason : string;
}

type report = {
  pages : int;
  declarations : int;
  dangling : (string * string) list;
  (** For each place that links or embedded resources name and that is no
      page, anchor or asset, the first page by name that names it, and the
      link as that page writes it. *)
  duplicate_ids : (string * string) list;
  (** Each page and an anchor it defines more than once, which a link to it
      could reach either of. *)
  pictures : int;
  undrawn : undrawn list;
  unresolved : string list;
  misgraded : Documentation_snapshot.misgraded list;
  unattributed : string list;
  tag_counts : (string * int) list;
  unknown_tags : (string * string) list;
  invalid_tags : (string * string * string) list;
}

val clean : report -> bool
(** Whether rendering and the producer found no dangling link, repeated
    anchor, failed picture, catalogue fault, unattributed declaration, or
    invalid tag. *)

val write :
  ?jobs:int ->
  ?draw:(string -> (string, Tikz.failure) result) ->
  ?on_page:(unit -> unit) ->
  ?accept:(report -> bool) ->
  ?sources:string list ->
  root:string ->
  output:string ->
  Documentation_snapshot.Reader.t ->
  report
(** Render [snapshot] in a private sibling directory and atomically install
    it at [output] only when [accept] accepts its report. The renderer never
    opens checked theories, source documents, proof observations, or kernel
    objects: all semantic display work has already been frozen in [snapshot].
    It reads each page from the snapshot as it renders it, and the search
    rows only once every page is written, so that what it holds while
    rendering does not grow with the search rows, nor with the pages beyond
    their paths and anchors.
    The source inventory beneath [sources], by default [root] alone, and the
    documentation inputs of [root] are recaptured before rendering and
    immediately before publication, and must match the fingerprints recorded
    by the checker: [sources] are the roots of the libraries the site spans. [on_page] runs after each page is written, on
    whichever domain wrote it. *)
