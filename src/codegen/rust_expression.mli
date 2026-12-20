(** The lowering of a checked source expression to a Rust expression,
    within the definition being lowered: native operations on presented
    datatypes, naturals, unsigned views and codata; calls of placed
    definitions, mapped operations and callbacks, with the references,
    copies and adapters their parameters require; and case analyses. *)

val lower :
  Rust_program.t -> Rust_types.t -> Rust_constructors.t -> Rust_eliminations.t -> Rust_unsigned.t ->
  Rust_definition.t -> Functional_ir.expression -> Rust_ir.expression
(** [lower program types forms eliminations unsigned] is the lowering of
    the program's expressions, writing unsigned arithmetic by [unsigned], given the state of the definition containing
    each. A call that finds a callback argument used again after it records
    the position for the callback to receive by reference, so that the
    definition is lowered again. *)
