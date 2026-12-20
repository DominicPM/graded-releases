(** Translate a closed evaluation item, or a named function of a structure
    containing only function definitions, into a Graded OCaml expression. *)
val structure : binding:string option -> Typedtree.structure -> string
