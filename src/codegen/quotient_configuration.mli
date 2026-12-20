(** Resolve explicit profile selections of checked quotient operation laws. *)
val assemble : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?implementations:Equation_bundle.selection -> ?contexts:Graded.Theory.t list ->
  Graded.Theory.t -> mappings:Mapping.t -> Profile.target ->
  (Functional_operation.selection * Profile.target, Problem.t list) result
(** Resolve each exact source operation, quotient type, and single named fact;
    reconstruct and validate its source receipt and its independent external
    contracts. The returned target has consumed these selections. No native
    implementation or compiled bytes are certified. *)
