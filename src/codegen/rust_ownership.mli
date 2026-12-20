(** Where a lowered Rust body moves, borrows and copies its values. *)

open Graded
open Kernel
open Rust_ir

type context = {
  input : Functional_native.input;
  code : Functional_ir.t;
  destination : Layout.destination;
  parameters : local list;
  datatype_layout : Datatype_layout.t;
  callable_names : string Locals.t;  (** The callback parameters, with their Rust type parameter names. *)
  named_local : string -> simple_type -> local;
  copy : simple_type -> bool;  (** Whether a type's values are [Copy]. *)
  carries_array : simple_type list -> simple_type -> bool;
      (** Whether a type holds an array, avoiding the types already seen. *)
  selection : string -> int option;  (** The field a selector call reads, by the callee's path. *)
  record_layout : local -> (constructor_ref * string list * simple_type list) option;
  self_call : string -> expression list -> bool;
  shared_callback : local -> bool;
  lent_positions : local -> int list;
  updaters : (constructor_ref * int * int * int) Terms.t ref;
      (** Each record update: the record's constructor, the field it replaces, and the positions of its
          parameters giving the record and the new field. *)
  lent_parameters : int list Terms.t ref;  (** The parameters each definition borrows. *)
  current_modules : string list;
  variables : simple_type -> string list;
  ownership : Rust_definition.ownership;
  callbacks : Rust_definition.callbacks;
  calls : Rust_definition.calls;
}

val by_reference : datatype_layout:Datatype_layout.t -> input:Functional_native.input -> simple_type -> bool
(** Whether a value of the type is taken apart by reference: a datatype laid
    out as a record, variant or tuple, unless a mapping represents it. *)

val apply : context -> expression -> expression * int list * (local -> bool)
(** Decide which parameters a body may borrow, and rewrite it so that each
    use of a local moves, borrows or copies it as ownership requires, taking
    records apart where that avoids a copy. Returns the rewritten body, the
    borrowed parameters' identifiers, and which locals are used repeatedly.
    A callback found to lend another argument is noted in the context, and
    the caller lowers the definition again. *)
