(** Primitive structural folds from an existing datatype's checked recursion
    theorem, introduced by conservative unique specification. *)
val define : ?parameters:Kernel.term list -> Environment.t -> name:Ident.t -> Datatype.t ->
  result_type:Kernel.simple_type -> cases:Kernel.term list -> Kernel.term * Kernel.thm
(** The algebra operations follow constructor order. Each receives all original
    constructor arguments, then the folded results of its recursive and nested
    arguments in declared order, a nested argument's result being its stored
    type at [result_type], and returns [result_type]. Their only free variables must be the distinct
    explicit [parameters], which become leading arguments of the defined fold.
    The returned theorem gives its exact constructor equations. Types may be
    empty; no default value or choice principle is introduced. Signature/type
    validation precedes declaration, and every failure restores the environment. *)
