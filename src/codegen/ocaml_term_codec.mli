(** The plan of the [Term_codec] functor that ends a single-unit OCaml export
    when the target selects [term_codec]: a codec for each type the roots'
    arguments and results reach, and each root with arguments, called on
    terms. A type with no term form gets a codec refusing both directions,
    with the reason, so that only a value that actually holds one fails. A
    root's argument that some root of the export computes, after leading
    arguments, is read natively where a term applies that root. *)

open Graded

(** What the plan reads from the lowering of the program: its request
    control and input, the natural model with its operations routed, how
    each source type is represented, the native form of each constructor,
    the placement of each value, the names of those at the unit's root, and
    the values that are unit thunks. [native_type] names type variables in
    the scope that [variable_scope] opens afresh. *)
type lowering = {
  control : Search_control.t;
  input : Functional_native.input;
  natural : Natural_model.t option;
  native_natural : Kernel.simple_type -> bool;
  unsigned : Kernel.simple_type -> bool;  (** Whether the type has a selected unsigned view. *)
  carrier : Kernel.simple_type -> Kernel.simple_type option;
  codata : Kernel.simple_type -> bool;
  opaque_quotient : Kernel.simple_type -> bool;
  datatype_layout : Datatype_layout.t;
  native_type : Kernel.simple_type -> Ocaml_ir.ty;
  variable_scope : unit -> unit;
  constructor_form : Kernel.term -> Ocaml_ir.constructor_form option;
  array_representation : Ocaml_array.representation;
  value : Kernel.term -> Layout.destination option;
  root_values : string list;
  thunks : Ocaml_ir.Names.t;
  qualified : Layout.destination -> string;
}

val refuse_numerals : Mapping.t -> unit
(** Refuse a selected carrier's numeral conversions, which serve only term
    codecs, when the target selects none. *)

val plan : lowering -> Ocaml_ir.term_codecs
(** The codecs, roots and native readings of the functor. A codec's name
    never shadows a value at the unit's root or a name of the functor's own
    code, and a name already taken is qualified by its enclosing modules
    before it is numbered. *)
