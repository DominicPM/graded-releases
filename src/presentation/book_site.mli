(** Standalone Markdown books, rendered by Graded without theory loading. *)

type anchor_style = Graded | Github
(** Source-heading identifiers: Graded uses -2 for the second duplicate,
    GitHub uses normalized Markdown identifiers and -1. *)

type repository = { root : string; files : string; directories : string; anchors : anchor_style }
(** Confined local repository and web bases for source-file/directory links. *)

type report = { pages : int; pictures : int }
val write : ?draw:(string -> (string, Tikz.failure) result) -> ?asset_root:string ->
  ?repository:repository -> ?publication_output:string -> ?cancelled:(unit -> bool) -> root:string -> output:string -> unit -> report
(** Read [root/book.json], whose [title] and ordered [chapters] describe the
    book. Each chapter has [title], [file] and optional nested [children].
    README.md becomes index.html in its directory; other Markdown files
    become .html. Chapter source links use normalized Markdown heading
    fragments with -1 for the second duplicate; generated anchors are mapped
    safely around page-frame identifiers. Source positions, local chapter anchors, image assets and
    diagram validation use the same engine as theory documentation.

    All inputs are bounded snapshots. Local links must resolve to chapters,
    copied images, or existing confined repository paths with configured web
    destinations. Every generated page/anchor is checked before replacing
    the previous site through {!Site_directory.publish}. Failures preserve
    the prior site. [publication_output] also checks a final publication path
    when a caller stages an additional typesetting pass. Source and output
    trees may not overlap destructively. Prose generation does not elaborate or check examples. *)
