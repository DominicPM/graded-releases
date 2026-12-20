(** The class context a derived instance needs.

    An instance of a class at a datatype [T α₁ … αₙ] tests each field of each
    constructor at the field's own type, so it needs a dictionary of the
    class at every field type. Resolution at a type constructor uses the
    instance declared for it, whose own context is resolved in turn; what
    remains is a set of constraints at the parameters, which become the
    instance's context. A phantom parameter, or one occurring only in
    recursive arguments or in the containers of nested arguments, is not
    constrained: a nested argument is compared through its container,
    whose operation the handler finds. *)

open Kernel

val infer : Syntax_context.t -> scope:Namespace.t -> type_class:Ident.t -> Datatype.t ->
  ((Ident.t * simple_type) list, string) result
(** The constraints at the datatype's parameters, as [(class, variable)]:
    for each variable, the classes required of it that no other class
    required of it reaches by superclass coercion, as a written sort is
    reduced, ordered by the parameter's position and then by class name. A
    field type mentioning the datatype itself other than as a recursive
    argument, as a list of [T] does, is refused; so is a field type the
    class has no instance at, naming the constructor and the type as
    [scope] spells it. *)
