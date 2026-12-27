(** The byte encoding of what a theory image records beside its kernel
    objects.  A writer collects integers, strings and source ranges into its
    payload and refers to every theorem, term and type by its index in one
    {!Kernel.Image}, so that each kernel object is recorded once, however it
    was shared, and read back as one shared value: a theorem up to
    {!Kernel.Image.recorded_alike}, a term up to {!Kernel.term_equal} and a
    type up to its structure. Ranges of the theory's own source store
    offsets in it, and those of an import positions relative to a command
    of it ({!range}). Readers check every reference and refuse
    malformed input with {!Malformed}; rebuilding a kernel object fails as
    {!Kernel.Image} does when its declarations have changed. *)

exception Unsupported of string
(** What a writer cannot record, such as a registration with no
    description; a theory with one has no image. *)

exception Malformed of string
(** Bytes that are not a payload this codec wrote, with what is malformed:
    the integers, strings, references and ranges a reader finds, the kernel
    image's structure, and what a client's own reader refuses. *)

val unsupported : string -> 'a
(** Raise {!Unsupported}. *)

val malformed : string -> 'a
(** Raise {!Malformed} naming what is malformed. *)

(** {1 Writing} *)

type writer

val writer : source:Source.t -> ?imported:(Source.t -> (Theory_name.t * Command_anchors.t) option) -> unit -> writer
(** A writer for the theory whose source this is. [imported] resolves
    snapshots from the checked import closure to their theory names and
    their commands' anchors. *)

val digest_writer :
  anchors:Command_anchors.t -> source:Source.t -> ?imported:(Source.t -> (Theory_name.t * Command_anchors.t) option) ->
  unit -> writer
(** A writer whose stream is digested ({!digest}) rather than read back: an
    interface digest. Each range of the theory's own source is recorded by
    the anchor of its start among [anchors], as a writer records a range of
    an import ({!range}), so that neither an edit moving the command as a
    whole nor one inside its body changes a range over the whole command. A
    value given to {!shared} again is recorded in full again, not by
    reference. *)

val encoding : writer -> bool
(** Whether the writer records bytes to be read back ({!writer}), not a
    digest ({!digest_writer}). A digest may leave out what is a function of
    what it records. *)

val int : writer -> int -> unit
(** A nonnegative integer. *)

val signed : writer -> int -> unit
val bool : writer -> bool -> unit
val string : writer -> string -> unit
val ident : writer -> Ident.t -> unit
val list : (writer -> 'a -> unit) -> writer -> 'a list -> unit
val option : (writer -> 'a -> unit) -> writer -> 'a option -> unit
val pair : (writer -> 'a -> unit) -> (writer -> 'b -> unit) -> writer -> 'a * 'b -> unit

val range : writer -> Source.range -> unit
(** A range of the writer's source; of an imported source by theory name and
    by the anchor of the command its start lies in ({!Command_anchors}), so
    that it is found again in that theory's source as it is when read, for
    as long as the command is there; or of any other source, whose text is recorded once for each snapshot
    ({!Source.identity}): synthetic sources that share a URI keep their own
    texts. *)

val thm : writer -> Kernel.thm -> unit
val term : writer -> Kernel.term -> unit
val type_ : writer -> Kernel.simple_type -> unit

type 'a table
(** Values recorded once per physical identity. *)

val table : hash:('a -> int) -> 'a table
(** An empty table; [hash] need only be consistent with physical identity. *)

val shared : 'a table -> (writer -> 'a -> unit) -> writer -> 'a -> unit
(** Record a value once in the table: a later occurrence of the same value
    refers to the first. *)

val contents : writer -> origin:Kernel.signature -> Kernel.signature -> string
(** The payload, then the kernel image of every recorded kernel object and
    of the declarations the signature makes beyond [origin]. *)

val digest : writer -> origin:Kernel.signature -> Kernel.signature -> string
(** The BLAKE2b-256 digest of what a {!digest_writer} wrote, with the
    recorded theorems, terms and types as the kernel encodes them
    ({!Kernel.Image.encode}), together with every declaration the
    signature makes beyond [origin]: each type and term once for each
    structure, and each declaration by its name and fingerprint. Neither
    stamps nor physical sharing enter it: equal digests mean equal streams
    over declarations of the same meaning, short of a collision of
    BLAKE2. *)

(** {1 Reading} *)

type reader

val integer : string -> int ref -> int
(** The integer written at the position, which moves past it. Raises
    {!Malformed} for one that is truncated or too large for a nonnegative
    [int]. *)

type kernel
(** A decoded kernel image with the bytes it was decoded from. *)

val kernel : string -> kernel * string
(** Split bytes {!contents} wrote into their kernel image and payload.
    Raises {!Malformed} where they are not such bytes. *)

val decoded : kernel -> Kernel.Image.t

val reader :
  authority:Kernel.Image.authority -> source:Source.t ->
  ?imported_theory:(Theory_name.t -> (Source.t * Command_anchors.t) option) -> kernel -> Kernel.signature array -> string -> reader
(** A reader of the payload whose kernel objects are rebuilt in the last of
    the signatures, the stages of making the image's declarations
    ({!Kernel.Image.stages}). Imported ranges use the checked source named
    by [imported_theory], at its command with the anchor's key. The reader
    refuses an imported range with no matching source or command. *)

val read_int : reader -> int
val read_signed : reader -> int
val read_bool : reader -> bool
val read_string : reader -> string
val read_ident : reader -> Ident.t
val read_list : (reader -> 'a) -> reader -> 'a list
val read_option : (reader -> 'a) -> reader -> 'a option
val read_pair : (reader -> 'a) -> (reader -> 'b) -> reader -> 'a * 'b
val read_range : reader -> Source.range
val read_thm : reader -> Kernel.thm

val read_thm_deferred : reader -> unit -> Kernel.thm
(** Read a theorem's reference now and admit the theorem when the result is
    first applied, as {!read_thm} would have, in the same signature and
    shared with every other reference to it, safely for any domain. What
    the reader keeps for that holds the image's kernel bytes, and its
    decoded image only while something else does, decoding the bytes again
    if need be. A refusal is raised then. *)

val read_term : reader -> Kernel.term
val read_type : reader -> Kernel.simple_type

type 'a read_table

val read_table : unit -> 'a read_table

val read_shared : 'a read_table -> (reader -> 'a) -> reader -> 'a
(** Read what {!shared} recorded: every reference to one recorded value is
    the same value. *)

val signature : reader -> Kernel.signature
(** The signature the reader rebuilds kernel objects in. *)

val skip_rest : reader -> unit
(** Pass over the rest of the payload unread, as a reader that has no use
    for a trailing section does before {!finish}. *)

val stage : reader -> int -> Kernel.signature
(** The signature after that many of the image's declarations. *)

val declared : origin:Kernel.signature -> Kernel.signature -> int
(** How many declarations a signature has made beyond [origin]: the stage
    of an image recorded from [origin] at which it stood. *)

val finish : reader -> unit
(** Raises {!Malformed} unless the payload was read exactly. *)
