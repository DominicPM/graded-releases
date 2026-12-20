(** The state of lowering one definition to Rust, grouped by concern. A
    definition may be lowered more than once, when a callback turns out to
    need references, and each attempt starts from fresh state. *)

open Graded
open Rust_ir

type naming = {
  requested : string Locals.t;  (** Names a mapping fixes for parameters, by binding. *)
  locals : local Locals.t ref;  (** The local of each binding seen so far. *)
  used : Names.t ref;  (** Names taken in the definition's scope. *)
  synthetic : int ref;  (** The next identifier for a local with no source binding. *)
  destructured : (int * int, local) Hashtbl.t;
      (** The field locals of a record parameter taken apart on entry, by
          parameter and field position. *)
}

type ownership = {
  clone_variables : Names.t ref;  (** Type variables that need [Clone]. *)
  static_variables : Names.t ref;  (** Type variables that need ['static]. *)
  forced_repeated : bool Locals.t ref;  (** Callbacks that must be callable more than once. *)
  escaping_callbacks : unit Locals.t ref;  (** Callbacks stored beyond the call. *)
  clone_callbacks : unit Locals.t ref;  (** Callbacks cloned at their uses. *)
}

type callbacks = {
  lending : (int, int list) Hashtbl.t;
      (** The argument positions at which each callback parameter receives a
          reference, as last decided. *)
  fixed : (int, int list) Hashtbl.t;  (** Those fixed by forwarding the callback to another definition. *)
  found_lending : bool ref;  (** Whether a call found another position, so that lowering restarts. *)
  reference_parameters : local list ref;  (** Parameters of closures given for callbacks that lend arguments. *)
}

type calls = {
  callees : (string, Kernel.term) Hashtbl.t;  (** The constant each call names, by its path from this module. *)
  common : (Functional_ir.expression * local) list ref;
      (** Calls a case's scrutinee makes and one branch makes again, each in its local. *)
}

type signature = {
  code : Functional_ir.t;
  generics : (string * string) list;  (** The definition's type parameters, by source variable. *)
  destination : Layout.destination;
  parameters : local list;
  callable_names : string Locals.t;  (** Callback parameters, with their Rust type parameter names. *)
  shared : unit Locals.t;  (** Callbacks received by shared reference. *)
  unsigned_parameter : Kernel.simple_type option;  (** The view a word function normalises its arguments to. *)
}
(** What is settled about the definition before its body is lowered. *)

type t = {
  signature : signature;
  naming : naming;
  ownership : ownership;
  callbacks : callbacks;
  calls : calls;
}

val naming : requested:string Locals.t -> used:Names.t -> naming
val ownership : unit -> ownership
val callbacks : unit -> callbacks
val calls : unit -> calls

val bind : control:Search_control.t -> valid:(string -> bool) -> naming -> ?boxed:bool -> Functional_ir.binding -> local
(** The local of a binding, named on first sight. A requested name is used
    as it stands; otherwise the first free numbering of the binding's name,
    or of [argument] when that is not a Rust identifier. *)

val named_local : control:Search_control.t -> naming -> string -> Kernel.simple_type -> local
(** A new local for a value with no source binding, named from a hint. *)

val shared_callback : t -> local -> bool
(** Whether a callback parameter is received by shared reference. *)

val store_callback : t -> local -> unit
(** Fixes a stored callback parameter to take every argument by value, as
    its stored type calls it, refusing one already forwarded to a callee
    that lends it references. *)

val bound_instance : t -> ty -> ty
(** A type with each type parameter the definition does not bind written
    as the unit type. Such a variable, like the dimension behind a word of
    symbolic width, can only index an erased value, which no computation
    inspects, so any instance serves. *)
