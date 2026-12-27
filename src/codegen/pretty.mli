(** Width-aware layout of generated source text.

    A document describes every way its text may be broken across lines; the
    renderer chooses, group by group from the outside in, to print a group on
    one line when it fits within the margin, and to break each of its optional
    line breaks otherwise. This is Wadler's prettier-printer algorithm, with
    the [if_broken] alternatives that ocamlformat's and rustfmt's layouts
    need, such as a trailing comma or a leading bar that only a broken group
    shows. The backends build their own layout rules from it;
    this module knows nothing of either language. *)

type t

val empty : t

val text : string -> t
(** Unbreakable text, which must not contain a newline. Its width is its
    number of Unicode scalar values. *)

val overhang : string -> t
(** Unbreakable text that may run past the margin when it ends its line, as
    ocamlformat lets the closing parenthesis of a tuple on one line: a group
    that ends a line with it fits without its room, though anything after it
    on the line needs that room too. It must begin within the margin, so of
    two overhangs ending a line only the last may run past it, as
    ocamlformat lets a tuple's parenthesis overrun the margin by a column
    but not after a nested tuple's. It is printed and measured like
    [text]. *)

val closer : string -> t
(** Unbreakable text closing a bracket, which a group containing it must fit
    but which may run past the margin after a group that ends a line before
    it, as ocamlformat lets the parentheses closing around a box overrun the
    margin. It is printed and measured like [text]. *)

val closed_by : string -> t -> t
(** The document followed by a {!closer} of the given text that belongs to
    the document's outermost group, so that the group fits on one line only
    with it: the bracket closing a box overruns the margin only after the box
    ends a line inside it. *)

val reserve : int -> t
(** Columns that the enclosing group needs free when it is printed on one
    line, though nothing is printed in them: a layout that a formatter only
    keeps on one line with room to spare. *)

val ( ^^ ) : t -> t -> t
val concat : t list -> t

val separate : t -> t list -> t
(** The documents with the separator between each adjacent pair. *)

val break : string -> t
(** The given text when its group is printed on one line, and a newline
    followed by the current indentation when the group is broken. *)

val space : t
(** [break " "]. *)

val cut : t
(** [break ""]. *)

val hardline : t
(** A newline that every enclosing group must break for. *)

val blank_line : t
(** Two newlines, leaving an empty line. *)

val nest : int -> t -> t
(** Indent the lines that the document's breaks start by this many more
    columns. *)

val align : t -> t
(** Indent the lines that the document's breaks start to the column at
    which the document begins. *)

val group : t -> t
(** Print the document on one line if it fits, and otherwise break its own
    breaks, leaving nested groups to decide for themselves. *)

val strict_group : t -> t
(** A {!group} that fits only when the overhanging text after it, up to the
    next line break, fits too, as ocamlformat closes a broken tuple on a line
    of its own when the closing parentheses after it would overrun the
    margin. *)

val if_broken : t -> t -> t
(** [if_broken broken flat] shows [broken] when the enclosing group is broken
    and [flat] when it is printed on one line. *)

val room : (int -> t) -> t
(** The document that the function gives for the number of columns between
    the current indentation and the margin, for a layout that depends on
    whether something fits on a line of its own, such as rustfmt's choice of
    a block for a match arm. It is measured as if the room were unlimited,
    and does not itself force an enclosing group to break. *)

val narrow : int -> t -> t
(** The document laid out within a margin this many columns nearer, as
    rustfmt lays out an item of a vertical list within one column less, to
    leave room for its comma. *)

val slack : int -> t -> t
(** The document printed on one line when it fits there with this many
    columns past the margin, a {!choose} within it then placed with that
    margin, and otherwise laid out as it would be without: its own groups,
    once it breaks, have no slack. An enclosing group
    measures it without the slack. ocamlformat so lets a call leading the
    first item of a broken tuple end a column past the margin. *)

val choose : (indent:int -> column:int -> margin:int -> t) -> t
(** The document that the function gives for the place where it is laid
    out: the indentation of its breaks, the column at which it begins and its
    margin. The function may measure candidate layouts there with
    {!layout_lines}, for a formatter's choices that compare rendered lines,
    such as rustfmt's between overflowing a call's last argument and putting
    every argument on a line of its own. Each place's choice is computed once.
    A choice placed with a hard line break makes an enclosing group break. *)

val fill : t list -> t
(** Words separated by single spaces, each break taken only when the next
    word would not fit on the line: paragraph filling. *)

val lines : string -> t
(** Text that may contain newlines, which become hard line breaks at the
    current indentation. Empty lines stay empty. *)

val flat_width : t -> int option
(** The width of the document printed on a single line, or [None] when it
    contains a hard line break. *)

val render : width:int -> t -> string
(** Lay the document out within the margin. Lines carry no trailing
    whitespace; a word wider than the margin overflows it. *)

val layout_lines : indent:int -> column:int -> margin:int -> t -> string list
(** The lines of the document laid out at a place, as {!choose} describes
    it; the first line includes the [column] columns before the document. *)
