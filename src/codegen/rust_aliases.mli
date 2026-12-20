(** The names of the type aliases a Rust program declares beside its items:
    a callable field of a datatype whose fields are named, written by its
    field's name where a definition writes it within a tuple, and a deeply
    nested ground type, named once in each module writing it by its
    constructors' names, so that [Double<Double<Unit>>] is
    [DoubleDoubleUnit]. A new name is numbered past the names its module
    already declares. *)

open Graded

type names = {
  field_aliases : (Layout.destination * string list * Rust_ir.ty) list;
      (** Each callable field type's alias, with the datatype's parameters it uses. *)
  field_names : (Layout.destination * (Rust_ir.ty * Rust_ir.ty) list) list;
      (** For each definition writing such a type within a tuple, the type
          as written and its named form. *)
  aliases : ((string * string list * Rust_ir.ty) * string) list;
      (** Each nested ground type's name, by file, module and spelling there. *)
}

val name : control:Search_control.t -> reserved:string list -> Rust_ir.datatype list -> Rust_ir.definition list -> names
(** The names, apart from the [reserved] crate-root names and every item
    and module declared beside them. *)
