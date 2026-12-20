(** A structure presentation, before any logical declaration. Constructing this
    value declares nothing and proves nothing. *)

(** A field: its canonical name, already qualified under the structure, and the
    type of its contents. *)
type field = { name : Ident.t; ty : Kernel.simple_type }

type t = { name : Ident.t; parameters : string list; fields : field list }
(** A structure must have at least one field, its field names must be distinct,
    and so must their basenames, which name the constructor's arguments,
    and every free type variable of the field types must occur exactly once in
    [parameters], whose order determines the new type constructor's argument
    order. Parameters absent from every field are phantom indices. A structure
    is not recursive: no field may mention the structure being declared, which
    the parser enforces by never putting the name in scope. *)

val check : t -> unit
(** Validate the presentation, refusing it with {!Refusal.Refused} and a legible message. The
    package calls this before declaring anything, so that a malformed structure
    is reported in its own terms rather than through the comprehension
    principle that would otherwise reject it. *)
