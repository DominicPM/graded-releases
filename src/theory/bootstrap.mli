(** Explicit construction of the representation theories used by declaration
    packages. No user axiom is added; all returned laws are kernel theorems. *)
type t = private {
  state : Environment.snapshot;
  nat_representation : (module Nat_representation.S);
  unit_representation : (module Unit_representation.S);
  product_representation : (module Product_representation.S);
  tuple : (module Tuple.S);
  datatype : (module Datatype.Package);
  nesting : unit -> (module Datatype.Nesting);
      (** A fresh resolution of nested arguments to certified containers,
          for one theory's elaboration, that [datatype] declares with:
          each theory certifies its own container layers. *)
  codata : (module Codata.Package);
  structure : (module Structure.Package);
  type_class : (module Type_class.Package);
}

val create : unit -> t
(** Construct a fresh, independent derived base over the shared kernel
    foundations. Imports should share one returned base rather than construct it twice. *)
