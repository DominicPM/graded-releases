(** Reduce a checked top-level initializer that finishes using only local
    computation and reviewed pure primitives. The result can contain
    records, variants, or sequences. Evaluation bounds both its steps and
    the size of its result and admits no register, environment, or undefined
    effects. Supply the declarations in source order and use [dependencies]
    to give the transitive set of earlier global bindings a declaration
    can read. A declaration with [reduce] disabled may still supply a
    value to a later reduction. [bitfields] uses the checked layouts
    recovered from Sail before its rewrites erase the generated bodies.
    [library_ones] identifies the installed Sail word-fill definition when
    its checked body was omitted from the snapshot. *)
val prepare :
  Libsail.Type_check.env ->
  pure:(Libsail.Ast.id -> bool) ->
  dependencies:(Libsail.Ast.id -> Libsail.Ast_compare.IdSet.t) ->
  bitfields:(string * (string * (int * int) list) list) list ->
  library_ones:bool ->
  Libsail.Type_check.tannot Libsail.Ast.fundef list ->
  reduce:bool -> Libsail.Type_check.tannot Libsail.Ast.pat ->
  Libsail.Type_check.tannot Libsail.Ast.exp -> Libsail.Type_check.tannot Libsail.Ast.exp option
