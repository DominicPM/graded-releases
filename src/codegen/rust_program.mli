(** The program-wide state of one Rust lowering, built once per [lower]:
    the selected unsigned views and those a boundary uses, the registry of
    placed item names, files and module paths, the declaration being
    lowered, from which paths are written, and the allocation of type
    parameter names. The state of lowering one definition is
    {!Rust_definition.t}. *)

open Graded
open Rust_ir

(** The tables the lowering of each definition reads and extends for the
    definitions after it, by source constant: each placed value's
    destination; the constants lowered as Rust constants; the type
    variables each definition's item requires to be [Clone] and ['static];
    how each callback parameter, by its index, is received; the positions of
    the function parameters each definition receives as shared [Rc<dyn Fn>]
    values rather than as callbacks; the positions of the array parameters
    each definition only reads, which it borrows; for each callback
    parameter the argument positions at which it receives a reference, the
    arguments the definition uses again after calling it;
    each function rebuilding a record with one field replaced, with the
    record's constructor by absolute path, the field's position and those of
    the parameters giving the record and the new field; each straight-line
    composition of record setters, with its parameters, body before
    ownership inserts copies, the definitions it calls by path, and its
    modules; the copies of sequence and structured values the program
    makes, latest first; each definition's arity and result type when it
    returns a callable; the type of each parameter as its item declares it;
    the definitions returning their closure as [impl Fn], those whose result
    representation is settled, and those called for a callable result before
    it was; the checked unary identities on unsigned views, by view, and the
    functions over unsigned views; and the enumerations the program tests
    for equality natively. *)
type tables = {
  values : Layout.destination Terms.t ref;
  constants : unit Terms.t ref;
  clone_requirements : Names.t Terms.t ref;
  static_requirements : Names.t Terms.t ref;
  callable_requirements : (int * callback) list Terms.t ref;
  shared_parameters : int list Terms.t ref;
  lent_parameters : int list Terms.t ref;
  lent_callback_arguments : (int * int list) list Terms.t ref;
  updaters : (constructor_ref * int * int * int) Terms.t ref;
  record_updates : (local list * expression * Kernel.term Calls.t * string list) Terms.t ref;
  clones : Native.clone list ref;
  callable_results : (int * Kernel.simple_type) Terms.t ref;
  parameter_types : Kernel.simple_type list Terms.t ref;
  opaque_results : unit Terms.t ref;
  settled : unit Terms.t ref;
  unsettled_uses : unit Terms.t ref;
  unsigned_identities : Kernel.simple_type Terms.t ref;
  unsigned_functions : unit Terms.t ref;
  equated : Layout.destination list ref;
}

type t

val create : Native_lowering.t -> t
(** Validates the natural model's paths, refuses the hybrid natural
    representation, which is an OCaml one, and revalidates each selected
    unsigned view and its storage. *)

val check_representations : t -> unit
(** Validates each representation mapping's target and codec paths, and
    refuses numeral conversions, which serve only OCaml term codecs. *)

val context : t -> Native_lowering.t
val tables : t -> tables

val natural_path : Natural_model.t -> string list -> string
(** A path of the natural model, which must name an external crate's item. *)

(** {1 Unsigned views} *)

val unsigned : t -> (Rust_word.storage * Mapping_entry.t) Types.t
(** Each selected unsigned view's storage and mapping entry, by source type. *)

val viewed : t -> Kernel.simple_type -> bool
val unsigned_storage : t -> Kernel.simple_type -> Rust_word.storage option

val use_unsigned : t -> Kernel.simple_type -> unit
(** Records that a boundary uses the type's view. *)

val used_unsigned : t -> Kernel.simple_type -> bool

val unsigned_problem : t -> Kernel.simple_type -> string -> 'a
(** Refuses, blaming the selection, or else the declaration, of the type's view. *)

val unsigned_occurrence : t -> Kernel.simple_type -> Kernel.simple_type option
(** The first type with a selected view within a type. *)

(** {1 Placement} *)

val valid : string -> bool
(** Whether a name is a Rust identifier and no reserved word. *)

val location : t -> Layout.destination -> unit
(** Validates a destination's name, module path and file, and records its
    modules. *)

val unique : t -> Layout.destination -> unit
(** Records a destination's item, refusing a second item of that path in
    its file. *)

val located : t -> file:string -> string list -> bool
(** Whether an item of the path is placed in the file. *)

val occupied : t -> Names.t
(** The names of the placed items, which local bindings share. *)

val modules : t -> Names.t
(** The names of the placed modules. *)

(** {1 Paths} *)

val enter : t -> Layout.destination -> unit
(** Makes the destination the declaration being lowered. *)

val current_modules : t -> string list
val current_destination : t -> Layout.destination option

val path : Layout.destination -> string
(** A destination's path from its crate root. *)

val prefix : string list -> string list -> bool
(** Whether the first module path is a prefix of the second. *)

val qualified : t -> Layout.destination -> string
(** The path of a destination from the declaration being lowered, refusing
    a reference to another file or to a private item outside the caller's
    module. *)

val representation_reference : t -> Mapping.representation -> string list -> string
(** The path of a representation's target or codec, refusing one that names
    a generated declaration. *)

val codata_path : t -> Codata_external.t -> string list -> string
(** The path of an external codata target, refusing one that names a
    generated declaration. *)

val representation : t -> Kernel.simple_type -> Datatype_layout.group
(** The layout group presenting a datatype, refusing a type with none. *)

(** {1 Type parameters} *)

val parameter_scope : t -> unit
(** Starts naming the type parameters of a new item, apart from every
    placed item and module. *)

val parameter : t -> string -> string
(** The Rust name of a source type variable in the current item: [T], [U],
    [V], [W], then [T4] onwards, skipping names taken. *)

val fresh_parameter : t -> (int -> string) -> string
(** The first of the candidate names, by index from zero, not yet taken in
    the current item, which it then takes. *)

(** {1 Calls} *)

val callback_lending : t -> Kernel.term -> int -> int list
(** The argument positions at which a definition lends references to the
    callback it receives at a parameter position, as last decided. *)

val lend : t -> Kernel.term -> Rust_ir.expression list -> Rust_ir.expression list
(** The arguments of a call of a definition, each one it takes by
    reference borrowed. *)

val named_callback : t -> Kernel.term -> bool
(** Whether a placed first-order definition that takes all its arguments
    at once can be passed as a Rust function item. *)

(** {1 Mappings} *)

val protected : t -> Kernel.term -> bool
(** Whether a mapping protects a source term from being unfolded. *)

val external_path : Mapping.operation -> string
(** The absolute path of a mapped operation's target, refusing one that is
    not an external crate's value or an explicit [crate] path. *)

val check_operations : t -> unit
(** Validates the target path of every mapped operation. *)

val natural_literal : Natural_model.t -> string -> Rust_ir.expression
(** A natural literal of the model: one within [u64] is passed to the
    model's small literal, when it has one, rather than parsed from its
    digits. *)

val encode : t -> Kernel.simple_type -> Rust_ir.expression -> Rust_ir.expression
(** A value converted to its type's external representation. A codec-free
    carrier is its own representation, which nothing converts. *)

val decode : t -> Kernel.simple_type -> Rust_ir.expression -> Rust_ir.expression
(** A value converted from its type's external representation. *)
