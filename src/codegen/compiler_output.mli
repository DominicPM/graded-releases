(** Compiler output is a bounded byte sequence, not necessarily UTF-8. *)
val fields : string -> (string * Graded_wire.Json.t) list
(** Readable [output], its byte count and UTF-8 validity. For malformed output,
    [outputBytesHex] preserves every original byte; the readable field replaces
    malformed sequences with U+FFFD. *)

val diagnostic : string -> string
(** Valid UTF-8 for a diagnostic, with lossless hexadecimal bytes when needed. *)
