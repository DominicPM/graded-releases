(** The byte encoding of what a theory image records beside its kernel
    objects.  A writer collects integers, strings and source ranges into its
    payload and refers to every theorem, term and type by its index in one
    {!Kernel.Image}, so that each kernel object is recorded once, however it
    was shared, and read back as one shared value: a theorem up to
    {!Kernel.Image.recorded_alike}, a term up to {!Kernel.term_equal} and a
    type up to its structure. Ranges store offsets within a particular
    source. Readers check every reference and refuse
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

val writer : source:Source.t -> ?imported:(Source.t -> Theory_name.t option) -> unit -> writer
(** A writer for the theory whose source this is. [imported] resolves
    snapshots from the checked import closure to their theory names. *)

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
(** A range of the writer's source, of an imported source by theory name, or of
    any other source, whose text is recorded once for each snapshot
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

(** {1 Reading} *)

type reader

val integer : string -> int ref -> int
(** The integer written at the position, which moves past it. Raises
    {!Malformed} for one that is truncated or too large for a nonnegative
    [int]. *)

val kernel : string -> Kernel.Image.t * string
(** Split bytes {!contents} wrote into their kernel image and payload.
    Raises {!Malformed} where they are not such bytes. *)

val reader :
  authority:Kernel.Image.authority -> source:Source.t -> ?imported_uri:(string -> Source.t option) ->
  ?imported_theory:(Theory_name.t -> Source.t option) -> Kernel.Image.t -> Kernel.signature array -> string -> reader
(** A reader of the payload whose kernel objects are rebuilt in the last of
    the signatures, the stages of making the image's declarations
    ({!Kernel.Image.stages}). Imported ranges use the checked source named
    by [imported_theory]. Older records use [imported_uri] for exact URI
    lookup. The reader refuses an imported range with no matching source. *)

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
