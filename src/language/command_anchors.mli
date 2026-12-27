(** Positions of a theory's source named by the commands they lie in.

    A range recorded by its command's anchor survives an edit elsewhere in
    the source: an edit that moves the command as a whole, or one inside its
    proofs, leaves its anchor's key unchanged, and the range is found again
    in the edited source by that key. An interface digest records ranges of
    the theory's own source this way, and a theory image those of its
    imports, so that an importer's image stays readable over an import
    whose interface an edit left unchanged. *)

type anchor = { key : string; start : int; body : int; stop : int }
(** A command of a source: a [key] that edits elsewhere do not change, and
    the positions where the command, with its documentation, [start]s,
    where its [body], its proofs, begins, and where it [stop]s. Before the
    first command lies the theory's header, whose key is ["header"]. *)

type t
(** The anchors of one source. *)

val make : length:int -> anchor list -> t
(** The anchors of a source of this length with these commands, which a
    parse of it finds; the header is the text
    before the first of them.
    @raise Invalid_argument for two commands with one key, or a command
    whose body does not lie between its start and stop. *)

val at : t -> int -> anchor
(** [at anchors offset] is the anchor of a position: that of the last
    command starting at or before it, or the header's. *)

val find : t -> string -> anchor option
(** The anchor with this key, if the source has one. *)

type position
(** A position recorded by its anchor. *)

val position : anchor -> int -> position
(** [position anchor at] records a position at or after the anchor's start:
    before its body, by its distance from the start; within its body or
    after it, by its distance from the stop. A range over the whole command,
    as a fact's origin is, is thus recorded alike however its body changes.
    @raise Invalid_argument for a position before the anchor's start. *)

val code : position -> int * int
(** A position as a pair of integers, to record. *)

val of_code : int * int -> position option
(** The position a pair from {!code} records, or [None] for a pair it never
    gives. *)

val resolve : anchor -> position -> int
(** Where a recorded position lies relative to an anchor with the same key,
    as {!position} counted it. *)
