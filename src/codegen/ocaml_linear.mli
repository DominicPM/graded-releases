(** Entry points that run without copying arrays in a mixed OCaml unit. *)

val check : control:Graded.Search_control.t -> Functional_program.t ->
  Functional_program.definition list -> Functional_ownership.t option -> string list -> unit
(** Reject missing or ambiguous roots, non-data boundaries and reachable
    copies, including those of shared instances. *)

val thread : control:Graded.Search_control.t -> qualified:(Layout.destination -> string) ->
  roots:Ocaml_ir.Names.t -> Ocaml_ir.definition list -> Ocaml_ir.definition list * Ocaml_ir.Names.t
(** Pass the calling convention explicitly from the selected roots to
    allocations and folds. The returned set names the definitions that
    acquired a leading Boolean parameter. Their public entries must retain
    the original calling convention. *)
