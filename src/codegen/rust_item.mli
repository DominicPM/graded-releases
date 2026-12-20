(** The lowering of one checked definition to a Rust item: its signature,
    from the type parameters its type needs and the callbacks it receives,
    its body, and the ownership its body then requires, recorded in the
    program's tables for the definitions after it. A definition may be
    lowered more than once, when a callback turns out to need references. *)

val lower :
  Rust_program.t -> Rust_types.t -> Rust_constructors.t -> Rust_eliminations.t ->
  forbid_clones:bool -> parameter_bindings:(int * string) list Rust_ir.Terms.t ->
  expression:(Rust_definition.t -> Functional_ir.expression -> Rust_ir.expression) ->
  Functional_program.definition -> Rust_ir.definition
(** [lower program types forms eliminations ~forbid_clones ~parameter_bindings
    ~expression] lowers a definition, naming its parameters as the mapping
    requests and its body's subexpressions by [expression], and refusing a
    copy of an array when [forbid_clones]. *)
