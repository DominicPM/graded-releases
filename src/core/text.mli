(** UTF-8 text: validation, code points, UTF-16 offsets, truncation,
    substring search and edit distance.

    Strings are byte sequences, and offsets are byte offsets unless a function
    says otherwise. Functions that count characters count Unicode code points,
    so that a character outside the Basic Multilingual Plane, four bytes of
    UTF-8 and two UTF-16 code units, is one character. *)

(** {1 Validation} *)

val invalid_offset : string -> int option
(** The byte offset of the first ill-formed UTF-8 sequence, or [None] when the
    whole string is valid UTF-8. *)

val repair : string -> string
(** The text with each ill-formed UTF-8 sequence replaced by U+FFFD, the
    replacement character, as [String.get_utf_8_uchar] delimits such
    sequences. Valid text is returned unchanged. *)

(** {1 Code points and UTF-16} *)

val code_points : string -> int
(** The number of code points in valid UTF-8 text. *)

val utf16_units : Uchar.t -> int
(** The UTF-16 code units of one character: two above U+FFFF, otherwise one. *)

val utf16_length : ?start:int -> ?stop:int -> string -> int
(** The UTF-16 code units of the valid UTF-8 bytes from [start] (default 0)
    up to [stop] (default the end), both of which must be character
    boundaries. A caller converting increasing offsets passes the previous
    offset as [start] and adds, so the whole conversion stays linear. *)

(** {1 Truncation} *)

val prefix : bytes:int -> string -> string
(** The longest prefix of the text of at most [bytes] bytes that ends at a
    character boundary: a character is never cut. *)

val truncate : bytes:int -> string -> string
(** The text itself when it has at most [bytes] bytes; otherwise its
    {!prefix} of [bytes] bytes followed by an ellipsis, […]. *)

(** {1 Search} *)

val find : ?from:int -> string -> string -> int option
(** [find text pattern] is the byte offset of the first occurrence of
    [pattern] in [text] at or after [from] (default 0), by Knuth–Morris–Pratt:
    linear in the lengths of both. The empty pattern occurs at [from]. *)

val contains : string -> string -> bool
(** [contains text pattern] is whether [pattern] occurs in [text]. *)

val occurrences : string -> string -> int list
(** [occurrences text pattern] is the byte offset of every occurrence of
    [pattern] in [text], overlapping ones included, in increasing order, found
    in one linear pass. Raise [Invalid_argument] on the empty pattern. *)

(** {1 Edit distance} *)

val distance : string -> string -> int
(** The edit distance between two texts, counted in code points, with
    insertion, deletion, substitution and the transposition of adjacent
    characters each costing one (optimal string alignment): [truht] is one
    edit from [truth], and [αβ] one from [βα]. *)

val nearest : string -> string list -> string list
(** [nearest written candidates] is at most three candidates other than
    [written] itself, nearest first and alphabetically among equals, within
    one edit in three characters of [written] (and at least one edit): the
    corrections worth suggesting for a misspelt name. *)
