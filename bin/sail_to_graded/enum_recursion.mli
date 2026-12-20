(** Split static calls to an exhaustive enum dispatcher so the resulting
    functions can be ordered without recursion. Every extracted arm is
    checked by Sail without the dispatcher argument. A measured dispatcher
    retains the compiler's explicit recursion limit and its guard. *)
val specialize : Saved_model.model -> string -> Saved_model.model
