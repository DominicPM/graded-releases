(** Two analyses of how evaluating the generated OCaml helpers can be
    observed: which helpers are order-free, so that the operands of their
    calls need no sequencing, and which constants can reach a selected work
    hook's charge. *)

open Graded

(** What the analyses read from the lowering of the program: the
    definitions in dependency order; whether a representation conversion or
    a work hook is selected; whether arrays may be updated in place, in
    Linear mode or within a root's call owning them; each source
    constructor's template and arity; the generic definition an instance
    shares; each generated helper's arity; each value's placement; and the
    qualified name of a placement. *)
type lowering = {
  context : Native_lowering.t;
  runtime_order : Functional_program.definition list;
  conversions : bool;
  hooks : bool;
  ordered_arrays : bool;
  constructors : (Ocaml_ir.constructor_template * int) Ocaml_ir.Terms.t;
  shared : Kernel.term -> Kernel.term;
  generated_arities : int Ocaml_ir.Terms.t;
  values : Layout.destination Ocaml_ir.Terms.t;
  qualified : Layout.destination -> string;
}

val order_free : lowering -> int Ocaml_ir.Native_names.t
(** The order-free generated helpers, by qualified name, with their arities.
    A helper is order-free when evaluating it cannot reach native code the
    client supplies: it applies no callback, selected operation, conversion
    or observer, and calls only order-free helpers; where arrays may be
    updated in place, it reads none through its entries either. None is
    when a conversion or work hook is selected. *)

val hooked : lowering -> unit Ocaml_ir.Terms.t
(** The constants whose evaluation can reach a work hook's charge: those
    calling a recursive definition, using an array or calling another such
    constant. Empty when no work hook is selected. *)
