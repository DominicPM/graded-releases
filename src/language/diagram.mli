(** Diagrams in documentation. A fenced code block whose info string begins
    with [mermaid], [tikz] or [interactive] is a figure rather than code:
    the documentation site draws it, and the editor's hover, which cannot, names it instead.
    The rest of the info string, if any, is the figure's caption, as in
    {v ```tikz The nine-point circle v}.

    A [tikz] block is one [tikzpicture] or [tikzcd] environment, written as
    in a paper, optionally preceded by [\usetikzlibrary{…}] lines; the site
    supplies the preamble ([amsmath], [amssymb], TikZ and [tikz-cd]). A
    [mermaid] block is a Mermaid diagram, beginning with its kind, such as
    [graph LR] or [sequenceDiagram].

    An [interactive] block contains one relative JavaScript path beneath
    [assets/diagrams/], relative to the configured mathematics root. HTML
    publication requires a companion SVG at the same path with [.svg] in
    place of [.js]. Checking validates the path, never reads or runs it.

    Checking validates the text of each diagram without drawing it and
    requires a concise caption describing its mathematical point. A malformed
    or uncaptioned figure is therefore an error where it is written rather
    than a broken or inaccessible page: braces and environments must balance,
    the TikZ must be a single picture with nothing that reads or writes files,
    loads packages or spells a control sequence indirectly, and a Mermaid diagram must name a kind Mermaid draws
    and balance its node brackets. *)

type language = Mermaid | Tikz | Interactive

val asset_path : string -> (string, string) result
(** Validate and trim one relative JavaScript path beneath [assets/diagrams/]. *)

val preview_path : string -> string
(** The companion SVG path for a validated JavaScript path. *)

val language_name : language -> string
(** As written in the info string: ["mermaid"], ["tikz"] or ["interactive"]. *)

val of_info_string : string -> (language * string) option
(** The diagram language an info string begins with and the caption after
    it, trimmed; [None] for an ordinary code block. *)

val of_code_block : Cmarkit.Block.Code_block.t -> (language * string * string) option
(** A fenced block's language, caption and text, lines joined by ["\n"]. *)

val validate : language -> string -> (unit, string) result
(** Whether the text is a well-formed diagram of the language; the error is a
    sentence describing the first problem found. *)
