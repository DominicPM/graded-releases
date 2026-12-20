(** Shared publication helpers for theory documentation and Markdown books. *)

val write_file : string -> string -> unit
(** Write a file, creating its parent directories. *)

val write_parts : string -> string list -> unit
(** Write a file of the parts one after another, as {!write_file} writes
    their concatenation, without joining them in memory. *)

val prepare : string -> unit
(** Create a staging site with the publication marker. *)

val part_bytes : int
(** The most bytes of items {!script_asset} puts in one file: 16 MiB. *)

val script_asset : path:string -> before:string -> ?continued:string -> after:string -> string list ->
  (string * string) list
(** The files of a script asset at [path], beneath [assets/], that runs
    [before ^ "[" ^ items ^ "]" ^ after] for the items, each a JSON value,
    in order: one file when the items take at most {!part_bytes}, and
    otherwise the first part at [path] and each further part [n] at
    [assets/parts/n/] followed by the rest of [path]. The first part runs
    [before] and [after] around its own items, and each further part
    [continued] (default [before]) and [after]: an asset that builds one
    value starts it afresh in the first part, which a reader that loads
    the asset again runs again, and adds to it in the others. The first
    file names the further parts in [window.gradedParts], under [path], so
    that the site's script, loading the asset, loads them all after it,
    one after another. Raise [Invalid_argument] for a path outside [assets/]. *)

val attribute_values : string -> string -> string list
(** [attribute_values name html] is the value of the attribute [name] on each
    tag of [html] that has it, in page order and as written, excluding the
    page base URL. Only real tags count: text, comments, CDATA sections and
    the raw content of [<script>] and [<style>] do not, nor does a tag that
    the page ends inside. *)

val percent_decode : string -> string
val external_link : string -> bool
(** Whether a destination has a URL scheme. *)

type pictures
val pictures : ?draw:(string -> (string, Tikz.failure) result) -> unit -> pictures
(** A per-publication drawing cache, shared safely across pages. *)

val picture_count : pictures -> int

type picture_occurrence = {
  key : string;
  tex : string;
  alt : string;
  ordinal : int;
}
(** One well-formed TikZ placeholder in a pre-picture page body. [alt] is
    the escaped attribute text exactly as written, and [ordinal] is its
    zero-based position among that page's placeholders. *)

val picture_occurrences : string -> picture_occurrence list
(** Inspect the placeholders which {!draw_pictures} would accept, in page
    order, without drawing them. An incomplete first placeholder leaves the
    rest of the page untouched by drawing and therefore ends this list too. *)

val draw_pictures : ?path:string -> pictures -> Html.t -> Html.t * (string * Tikz.failure) list
(** Replace TikZ placeholders with themed SVGs; report failed drawings. *)

val inline_previews : ?path:string -> (string -> string option) -> Html.t -> Html.t
(** Inline validated interactive SVG previews with unique identifiers. The
    function finds the bytes of a figure by its site path. *)
