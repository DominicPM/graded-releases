(** A research tool's parameters: each is a field that both states its JSON
    Schema, as the tool advertises it, and decodes its member of the call's
    arguments through {!Graded_wire.Codec}, so that what a tool accepts is
    exactly what it says it accepts. A decoding failure names the argument
    at fault, as [view: expected one of state, facts, methods, handles]. *)

type 'a field
(** One named parameter of a tool. *)

val name : 'a field -> string

val text : ?description:string -> string -> string field
(** A string parameter. *)

val integer : ?description:string -> string -> int field
(** An integer parameter. *)

val bounded : ?description:string -> minimum:int -> maximum:int -> string -> int field
(** An integer parameter from [minimum] to [maximum] inclusive. *)

val flag : ?description:string -> string -> bool field
(** A boolean parameter. *)

val choice : ?description:string -> string -> (string * 'a) list -> 'a field
(** A parameter taking one of a fixed set of names, which its schema lists
    as an [enum]. *)

val texts : ?description:string -> string -> string list field
(** An array of strings. *)

val field : ?description:string -> string -> Graded_wire.Json.t -> 'a Graded_wire.Codec.t -> 'a field
(** A parameter of the given schema (without its description), decoded
    through the codec. *)

val structured : ?description:string -> string -> Graded_wire.Json.t -> Graded_wire.Json.t field
(** A parameter whose schema is given (without its description), decoded
    as the JSON value itself, which the schema's type is checked against. *)

(** {1 Decoding} *)

val required : 'a field -> Graded_wire.Json.t -> 'a
(** The field's member of the arguments, which must be present. *)

val optional : 'a field -> Graded_wire.Json.t -> 'a option
(** The field's member, or [None] when the arguments have none. *)

val defaulted : 'a field -> default:'a -> Graded_wire.Json.t -> 'a
(** The field's member, or [default] when the arguments have none. *)

val present : 'a field -> Graded_wire.Json.t -> bool
(** Whether the arguments give the field. *)

(** {1 Schemas} *)

type property = string * Graded_wire.Json.t
(** A parameter's name and its JSON Schema. *)

val property : 'a field -> property

val object_schema : ?required:string list -> ?dependent:(string * string list) list -> property list -> Graded_wire.Json.t
(** An object of the given properties and no others. Each [(name, names)] of
    [dependent] states that the properties [names] are required whenever
    [name] is present, as JSON Schema's [dependentRequired]. *)

val check : property list -> string list -> Graded_wire.Json.t -> unit
(** Check a call's arguments against a tool's properties and required
    names before it runs: every argument is a property, of the type and
    among the names its schema states, and every required one is present.
    A failure raises {!Graded_wire.Json.Schema} at the argument's name, or
    [Invalid_argument] for an unknown argument. *)
