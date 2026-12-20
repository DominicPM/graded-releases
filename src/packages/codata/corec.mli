(** Pure preparation for checked copattern compilation. *)
type row = private {
  observation : int;
  inputs : Kernel.term list;
  indices : Kernel.term list;
  body : Kernel.term;
  patterns : Match_spec.pattern list;
  guard : Kernel.term option;
}
type prepared = private {
  presentation : Corec_spec.t;
  codata : Codata_registry.t;
  substitution : (Kernel.simple_type * Kernel.type_variable) list;
  input_types : Kernel.simple_type list;
  rows : row list;
}
val prepare : ?proof:bool -> Syntax_context.t -> Corec_spec.t -> prepared

val define : datatype:(module Datatype.Package) -> unit:(module Unit_representation.S) -> tuple:(module Tuple.S) ->
  Environment.t -> Corec_spec.t -> Kernel.thm list
(** Reconstruct a definition atomically, its state a tuple of its inputs, or
    [unit]'s value for a function of none. A name already declared is
    refused before anything is declared. The equations are returned without
    changing the simplifier; registration belongs to the checked caller. The
    definition is retained as executable code, a corecursive entry carrying
    the equations, which confers no compilation authority. *)

val specification : Environment.t -> Corec_spec.t -> Specification_spec.t
(** Complete input patterns and form the exact unique-solution obligation for
    general corecursion. No declarations are made and no productivity assumed. *)

val computation_rules : Syntax_context.t -> Corec_spec.t -> Kernel.thm list -> Kernel.thm list
(** Refuse rules that unfold an unobserved value, inspect the new function in
    a guard, or put a recursive call inside another recursive call. Accepted
    rules remove an observation before returning a recursive continuation,
    directly or beneath certified finite-layer and product constructors, or
    pointwise under fixed-domain function abstractions. Case analyses
    may select guarded branches using a scrutinee free of recursive calls. *)
