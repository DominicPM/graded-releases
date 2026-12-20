(** Bounded JSON for untrusted editor and extension messages. Numbers retain
    their decimal spelling; no floating-point round trip can change an ID.
    Three failures are distinct: text that is not JSON ({!Error}, at a byte
    offset), JSON of the wrong shape ({!Schema}, at a path), and a value that
    cannot be written ({!Unencodable}). *)
type t =
  | Null
  | Bool of bool
  | Number of string
  | String of string
  | Array of t list
  | Object of (string * t) list

type error = { offset : int; message : string }
(** Why input text is not JSON, and the byte offset where that was found. *)

exception Error of error
(** Raised only by {!parse}. *)

exception Schema of { path : string list; message : string }
(** A JSON value is not of the shape expected: why, and where, as the members
    and [[index]] elements leading to it from the value decoding began with. *)

exception Unencodable of string
(** Raised only by {!encode}: a value that is not valid JSON, or whose
    encoding exceeds its limits. *)

val parse : ?max_bytes:int -> ?max_depth:int -> ?max_nodes:int -> string -> t
(** Reject malformed UTF-8, unpaired UTF-16 escapes, duplicate object keys,
    non-JSON numbers, trailing input and exceeded resource limits. The
    default limits are 1 MiB of input, nesting 128 deep and 100,000 values. *)

val members : ?max_bytes:int -> ?max_depth:int -> ?max_nodes:int -> string list -> string -> (string * t) list
(** The members of a JSON text's top-level object with the given names, in
    order, building no other value: the rest is checked exactly as {!parse}
    checks it, under the same limits, but never built. [[]] for a text that
    is JSON but not an object. Raises {!Error} wherever {!parse} would. *)

val encoded_size : ?max_bytes:int -> ?max_depth:int -> t -> int
(** Validate and count the encoded bytes using the encoder's exact rules,
    without allocating an encoded payload. Raises [Unencodable] on refusal. *)

val retained_bytes : ?poll:(unit -> unit) -> ?max_depth:int -> max_bytes:int -> t -> int
(** Bound the OCaml storage of JSON constructors, strings, list cells and
    object pairs, including headers and string padding. Shared subvalues are
    conservatively counted each time they occur. This measures storage, not
    encoded bytes, and does not validate JSON spellings or UTF-8. Refuses
    exceeded storage/depth limits with [Unencodable]; [poll] runs per value,
    and its cancellation or resource exceptions propagate unchanged. *)

val encode : ?max_bytes:int -> ?max_depth:int -> t -> string
(** Compact JSON. Strings must be UTF-8 and numbers JSON spellings, and
    member names unique; the default limits are 1 MiB of output and nesting
    128 deep. *)

val integer : int -> t
(** An integer in its canonical decimal spelling. *)

val as_integer : t -> int
(** An integer written in canonical decimal, as {!integer} writes one: no
    sign on zero, no leading zeros, fraction or exponent, and within the
    native range. [-0], [1.0] and [1e3] are rejected. *)

val as_string : t -> string
(** A string's text. *)

val as_array : t -> t list
(** An array's elements. *)

val as_object : t -> (string * t) list
(** An object's members, in order. *)

val member : string -> t -> t
(** Require a unique object member. *)

val member_opt : string -> t -> t option
(** An object member that may be absent: [None] when the object has no
    member of that name. The value must still be an object, and the member
    unique. *)

val field : string -> (t -> 'a) -> t -> 'a
(** [field name decode json] decodes the unique member [name], adding [name]
    to the path of any {!Schema} failure decoding it. *)

val elements : (t -> 'a) -> t -> 'a list
(** Decode every element of an array, adding its [[index]] to the path of
    any {!Schema} failure decoding it. *)

val within : string -> (unit -> 'a) -> 'a
(** [within segment decode] adds [segment] to the front of the path of any
    {!Schema} failure of [decode]. *)

val schema_message : string list -> string -> string
(** A {!Schema} failure as one line, as [params.textDocument.uri: expected a
    string]; with an empty path, the message alone. *)
