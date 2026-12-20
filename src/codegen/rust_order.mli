(** The order in which a Rust program's definitions are lowered. *)

val lower_all : Rust_program.t -> lower:(Functional_program.definition -> Rust_ir.definition option) ->
  Functional_program.definition list -> Rust_ir.definition list
(** Lowers the definitions in their dependency order. The functions of a
    call cycle are lowered together, again until the [Clone] and ['static]
    bounds each requires of the others' type variables, and the parameters
    their calls lend, settle, within a bound on the rounds; each member's
    arity, result and parameter types are known before any is lowered. A
    shared instance, once its generic definition is lowered, runs that
    definition's item: it inherits its callable result, parameter types,
    callback modes, lent positions and placement, and the bounds on a type
    parameter become bounds on the variables of the type the instance
    substitutes for it. A definition [lower] withholds, giving [None], is
    left out, and no instance shares its item. *)
