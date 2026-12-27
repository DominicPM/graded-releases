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

val object_schema : ?required:string list -> ?dependent:(string * string list) list -> ?exclusive:string list list ->
  property list -> Graded_wire.Json.t
(** An object of the given properties and no others. Each [(name, names)] of
    [dependent] states that the properties [names] are required whenever
    [name] is present, as JSON Schema's [dependentRequired]. Each group of
    [exclusive] admits at most one of its properties, stated as JSON Schema's
    [not] of an [anyOf] that requires each pair of them. *)

val check : Graded_wire.Json.t -> Graded_wire.Json.t -> unit
(** [check schema arguments] checks a call's arguments against a tool's
    {!object_schema} before it runs: every argument is a property, of the
    type and among the names its schema states, no two of an [exclusive]
    group are given, every required one is present, and so is every one a
    present argument requires, checked in that order, so that a conflict is
    refused as one, as [uri: supply one of theory or uri, not both], before
    what either argument would require. A failure
    raises {!Graded_wire.Json.Schema} at the argument's name. An unknown
    argument's message suggests the accepted names spelt nearest it
    ({!Graded.Text.nearest}) and lists every accepted name, as
    [job: unknown argument; did you mean jobs? Accepted: handle, jobs]. *)
