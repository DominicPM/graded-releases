(** Documentation as the Markdown of an editor hover.

    Hover Markdown has no mathematics and no way to name a declaration, so
    both are written as images and links with URIs of Graded's own, which an
    editor client rewrites and which read acceptably where it does not:

    - a resolved reference is a link to [graded:KIND/NAME], showing the name
      as code (an unresolved one is code alone);
    - [$tex$] is an image whose alternative text is the TeX, at
      [graded-math:inline,TEX]; [$$tex$$] is one at [graded-math:display,TEX]
      on a line of its own;
    - a diagram ({!Graded.Diagram}), which a hover cannot draw, is an italic
      line naming it, with its caption, as a figure drawn on the
      documentation site.

    The tags of the documentation ({!Graded.Documentation.tags}) are not part
    of its text; they follow it as a final line, [*Tagged* `#set:key`, …].

    KIND is a {!Graded.Documentation.kind_name}; NAME and TEX are
    percent-encoded, leaving only [A-Z a-z 0-9 - . _ ~] unescaped. *)

val render : Graded.Documentation.t -> string

val escape : string -> string
(** Plain text as Markdown that displays it literally. *)

val fence : ?language:string -> string -> string
(** A fenced code block longer than any run of backticks in the code. *)
