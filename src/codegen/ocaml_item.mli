(** The lowering of one checked definition to an OCaml item: its
    parameters, named as the mapping requests, its body, the conversions at
    a mapped representation's boundary, the normalisation of the unsigned
    views its parameters take, and the copies of the arrays a root's entry
    consumes when updating in place. *)

val lower :
  Ocaml_program.t -> Ocaml_types.t -> Ocaml_views.t -> Ocaml_constructors.t -> Ocaml_eliminations.t ->
  Ocaml_arrays.t -> Ocaml_unsigned.t -> values:Layout.destination Ocaml_ir.Terms.t ->
  order_free:int Ocaml_ir.Native_names.t -> parameter_bindings:(int * string) list Ocaml_ir.Terms.t ->
  deferred_constants:Ocaml_ir.Names.t -> Functional_program.definition -> Ocaml_ir.definition
(** [lower program types views forms eliminations arrays unsigned ~values
    ~order_free ~parameter_bindings ~deferred_constants] lowers the
    program's definitions in their runtime order, each placed value at its
    destination in [values]. Calls of the [order_free] items may take their
    arguments in any order, and each of the [deferred_constants] is
    referenced by applying it to the unit value. *)
