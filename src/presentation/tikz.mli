(** TikZ pictures drawn as SVG by the TeX toolchain, when one is installed:
    [pdflatex] compiles the picture in a standalone document, without shell
    escape, and [pdftocairo] (from Poppler) converts the page to SVG. The
    preamble loads [amsmath], [amssymb], TikZ with the [angles], [quotes],
    [calc], [intersections], [arrows.meta] and [through] libraries, and
    [tikz-cd]. It supplies a small-text and Stealth-arrow baseline, [graded
    box], [graded arrow], [graded callout] and [graded leader] styles, rounded
    joins, and the restrained {!palette} as [gradedblue], [gradedred],
    [gradedgreen], [gradedamber] and [gradedviolet]. The ordinary [blue] and
    [cyan], [red], [green] and [teal], [orange], and [purple] and [violet]
    names resolve to those hues so old and new library figures share a
    visual grammar; a picture may load further TikZ libraries itself. *)

val palette : (string * (int * int * int)) list
(** The diagram palette, the one table of its hues: each hue's name and the
    RGB colour a drawing is made in. A drawing on the site shows the hue
    [name], and its tints and shades, in the stylesheet's [--figure-name]
    colour for the reader's theme. *)

val default_cache : unit -> string option
(** The user's own cache of drawings, {!User_cache.directory} [tikz]. *)

val ready : unit -> (string, string) result
(** The cache to {!draw} into, once [pdflatex], [pdftocairo] and TeX's
    [kpsewhich] are on the [PATH], a sandbox that {!draw} confines TeX with
    is available ([/usr/bin/sandbox-exec] on macOS, [bwrap] on the [PATH]
    elsewhere), and the {!default_cache} is private, as {!draw} requires it;
    otherwise why no picture can be drawn, naming the missing program, the
    missing sandbox or the cache's fault. It runs none of them. *)

val pictured : Graded.Source.t -> bool
(** Whether a theory's documentation has a TikZ picture to draw: a
    [tikz] fence in a run of [///] lines ({!Graded.Documentation.tikz_pictures}).
    Lexes only a theory whose text mentions [tikz]; one that does not lex
    has none. *)

type failure = {
  message : string;  (** Why the picture could not be drawn. *)
  line : int option;  (** The line of the picture where TeX stopped, counting from 1, if it named one. *)
}

val failure : string -> failure
(** A failure that names no line of the picture. *)

val draw : ?timeout:float -> cache:string -> string -> (string, failure) result
(** The SVG of a picture, a [tikzpicture] or [tikzcd] environment as
    {!Graded.Diagram} admits it, or why it cannot be drawn: TeX's first
    error as {!tex_error} gives it, or the failure of a tool or the cache.
    Drawings are kept in [cache] by a digest of the whole document, of what
    [pdflatex --version] and [pdftocairo -v] report, and of the files of the
    packages the preamble loads as [kpsewhich] finds them, asked once a
    process, so an unchanged picture is drawn once for each TeX, package
    update and Poppler it meets. A cached drawing is used as it stands, so [cache] must be
    private: it is created with mode [0o700] if absent, and a cache that is
    not a directory of its own (a symbolic link is refused), that another
    user owns, or that its group or other users may write is an error,
    before any drawing is read or program run. Safe to call from several
    domains at once. The drawing's two owned child processes share
    [timeout] seconds (default 30, positive and finite), and the version
    queries, asked before the drawing begins, have 30 seconds of their
    own; timeout or diagnostic output beyond 128 KiB terminates and reaps
    the child. SVG files are limited to 16 MiB, and temporary files are removed
    on success and failure.

    TeX can read any file its process can, whatever [-no-shell-escape] and
    kpathsea's [openin_any] say, and a picture's [\input] would publish what
    it read. So [pdflatex] runs in a sandbox: Seatbelt through
    [sandbox-exec] on macOS, Bubblewrap ([bwrap]) on Linux. It may read only
    the system's libraries and programs, the TeX trees and configuration
    directories that [kpsewhich] expands [$TEXMF] and [$TEXMFCNF] to (asked
    with the versions), the engine's own directory and the drawing's working
    directory, may write only the working directory, and has no network.
    Without a sandbox nothing is drawn. [pdftocairo] reads only the PDF the
    confined TeX wrote, and runs unconfined. *)

val drawer : ?jobs:int -> unit -> string -> (string, failure) result
(** How a site or book draws its pictures: {!draw} into the cache {!ready}
    names, asked once, with at most [jobs] drawings in progress at once
    across every domain (unbounded when absent). When the toolchain is not
    {!ready}, every picture fails with the reason. Raise [Invalid_argument]
    when [jobs] is not positive. *)

val tex_error : string -> failure
(** TeX's first error in the log of drawing a picture, with the text of the
    line where TeX stopped up to there, and that line counted from the
    picture's first line rather than the document's. *)

val size : string -> (float * float) option
(** An SVG's width and height in CSS pixels, read from the dimensions
    [pdftocairo] writes in points on its root element. *)

val forget_unused : cache:string -> unit
(** Delete drawings not read for a month, and the working directories of
    runs that were killed. Age is the measure because the size of one site
    would let a small build evict a whole library's drawings. *)
