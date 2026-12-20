(** Generate rechecked instances of Sail functions at each value of
    their unique explicitly finite numeric parameter. Include
    explicit measure helpers. Redirect calls with a statically known width
    or dispatch on an immutable numeric value in scope when Sail checks each
    branch at its specialised width. When a nonrecursive function's
    representation is independent of that index, its original entry point
    can also dispatch to the rechecked instances. *)
val specialize : Saved_model.model -> string list -> Saved_model.model * (string * string list) list
