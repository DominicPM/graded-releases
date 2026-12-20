[@@@warning "+4"]

(** The order here is the explicit bootstrap dependency graph. *)
type t = {
  state : Environment.snapshot;
  nat_representation : (module Nat_representation.S);
  unit_representation : (module Unit_representation.S);
  product_representation : (module Product_representation.S);
  tuple : (module Tuple.S);
  datatype : (module Datatype.Package);
  nesting : unit -> (module Datatype.Nesting);
  codata : (module Codata.Package);
  structure : (module Structure.Package);
  type_class : (module Type_class.Package);
}

let create () =
  let environment = Environment.create Environment.initial in
  let module E = struct let environment = environment end in
  let module N = Nat_representation.Make (E) in
  let module O = Unit_representation.Make (E) in
  let module P = Product_representation.Make (E) in
  let module T = Tuple.Make (P) in
  let module D = Datatype.Make (E) (N) (O) (T) in
  let module Co = Codata.Make (D) (O) (T) in
  (* Nested arguments are certified as containers, which are built with the
     base package; declarations resolve them through this layer. *)
  let module Nesting = Datatype_nesting.Make (D) (O) (T) in
  let module Data = Datatype.With_nesting (D) (Nesting) in
  let module R = Structure.Make (T) in
  let module C = Type_class.Make (R) in
  { state = Environment.snapshot environment;
    nat_representation = (module N); unit_representation = (module O);
    product_representation = (module P); tuple = (module T);
    datatype = (module Data); nesting = Nesting.scoped; codata = (module Co); structure = (module R); type_class = (module C) }
