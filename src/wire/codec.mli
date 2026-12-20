(** Small, typed bidirectional schemas for protocol values. Variant tags are
    explicit and unknown tags are rejected; no OCaml runtime value is decoded.
    Decoding a value of the wrong shape raises {!Json.Schema}, whose path
    leads from the value decoding began with to the part at fault. *)
type 'a t = { encode : 'a -> Json.t; decode : Json.t -> 'a }

type 'a case
(** One alternative of a {!variant}: its tag and the schema of its payload. *)

val string : string t
(** A JSON string. *)

val integer : int t
(** An integer, as {!Json.integer} writes and {!Json.as_integer} reads it. *)

val bounded : minimum:int -> maximum:int -> int t
(** An integer from [minimum] to [maximum] inclusive; any other is rejected,
    saying the range. *)

val boolean : bool t
(** A JSON boolean. *)

val json : Json.t t
(** Any JSON value, unchanged. *)

val enumeration : (string * 'a) list -> 'a t
(** One of a fixed set of values, each written as its name, a JSON string.
    An unknown name is rejected, listing the names; the names must be
    distinct, which is checked with [Invalid_argument], and every value to
    encode must be among them. *)

val list : 'a t -> 'a list t
(** A JSON array of elements of one schema. *)

val pair : 'a t -> 'b t -> ('a * 'b) t
(** A JSON array of exactly two elements. *)

val triple : 'a t -> 'b t -> 'c t -> ('a * 'b * 'c) t
(** A JSON array of exactly three elements. *)

val map : ('a -> 'b) -> ('b -> 'a) -> 'a t -> 'b t
(** [map decoded encoded schema] reads and writes another type through
    [schema]: [decoded] converts what it reads, [encoded] what is written. *)

val case : string -> 'a t -> ('a -> 'b) -> ('b -> 'a option) -> 'b case
(** [case tag payload inject project] is the alternative written
    [[tag, payload]]: [inject] makes a value from its payload, and [project]
    recognises a value of this alternative and gives its payload. *)

val variant : 'a case list -> 'a t
(** A tagged union, written [[tag, payload]]. Tags must be distinct, and
    every value to encode must belong to one of the cases; both are checked
    with [Invalid_argument], as they are defects of the schema. An unknown
    tag is rejected. *)

val member : string -> 'a t -> Json.t -> 'a
(** [member name schema value] decodes the member [name] of the object
    [value], which must be present. A failure's path begins with [name],
    so that it names the member at fault. *)

val optional : string -> 'a t -> Json.t -> 'a option
(** The member [name], decoded, or [None] when the object has none. *)

val defaulted : string -> 'a t -> default:'a -> Json.t -> 'a
(** The member [name], decoded, or [default] when the object has none. *)

val reject : string -> 'a
(** Reject the value being decoded, raising {!Json.Schema} with the message. *)
