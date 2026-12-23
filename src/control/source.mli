(** Immutable UTF-8 source snapshots. Byte offsets are the internal coordinate
    system; conversion to editor UTF-16 positions is explicit and checked. *)
type t

type position = { line : int; character : int }
(** Zero-based line and UTF-16 code-unit column, as used by LSP. *)

type range = private { source : t; start : int; stop : int }
(** Half-open byte interval in one particular source snapshot. *)

val make : uri:string -> version:int -> string -> t
(** Reject invalid UTF-8 with {!Refusal.Refused}, naming the byte, line and
    column of the first invalid sequence: a corrupt file is the reader's
    input, not a defect, and a caller that reads files or editor buffers
    reports the refusal against the file. Snapshots with the same URI remain
    distinct values; callers must compare versions before displaying
    results. *)

val identity : t -> int
(** An in-process identity for this exact immutable snapshot, for resource
    accounting. It does not certify content, versions, or logical identity. *)

val uri : t -> string

val version : t -> int

val text : t -> string

val retained_bytes : t -> int
(** Constant-time storage reservation for the snapshot record, UTF-8 text,
    URI and eager line-index array, including headers and padding. Distinct
    snapshots are charged independently; strings shared between them or
    between URI and text may be conservatively counted twice. This excludes
    weak, bounded per-domain position caches and allocator overhead, and is
    not a measurement of process RSS. *)

val range : t -> int -> int -> range
(** Require ordered offsets within the source, on UTF-8 character boundaries. *)

val whole : t -> range

val slice : range -> string

val position : t -> int -> position
(** Convert a byte boundary to an editor position. A line ends at a line
    feed, CRLF or a carriage return no line feed follows, as LSP and the
    lexer have it.
    Repeated queries on long lines reuse bounded, weakly held checkpoints. *)

val offset : t -> position -> int
(** A column beyond the end of its line denotes the line end, as LSP 3.17
    requires. Reject nonexistent lines, negative columns and positions inside
    surrogate pairs. Line-ending bytes do not form editor columns. Repeated
    queries share the checkpoints used by {!position}. *)

val line : t -> int -> string
(** Return a line without its line ending. *)

val compare_range : range -> range -> int
(** Stable order by document identity, version and location, independent of
    allocation order. Source contents break ties between divergent snapshots. *)

val equal_range : range -> range -> bool
(** Whether two ranges are the same interval of the same snapshot, as
    structural equality decides it: a snapshot is equal only to itself, so
    the snapshots are compared by identity, never by their text or line
    index, and the comparison takes constant time however large they are. *)

val same_extent : range -> range -> bool
(** Whether two ranges cover the same bytes of one document holding the same
    text there, at any of its versions. Two loads of an unchanged document,
    such as an editor overlay and the file on disk, are distinct snapshots
    whose ranges denote the same source. *)

type change =
  | Replace_all of string
  | Replace of { start : position; stop : position; text : string }

val change : ?max_bytes:int -> t -> version:int -> change list -> t
(** Apply editor changes in order: each range addresses the result of the
    preceding change. Require a strictly newer version. Inserted text that is
    not valid UTF-8 is refused with {!Refusal.Refused}, and reversed ranges
    and positions inside surrogate pairs with [Invalid_argument]; each is
    rejected atomically.
    [max_bytes] bounds intermediate buffers as well as the result. Ranged
    edits are applied to one editing buffer: each costs its own size, the
    distance from the previous edit and the lines it replaces, and only
    inserted text is validated. The result is materialised once. *)
