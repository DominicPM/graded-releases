(** Resolve logical antiquotations in the theory snapshot where their OCaml
    module was declared. The target service must admit that snapshot's objects. *)
type value =
  | Type_reference of Graded.Kernel_request.reference
  | Term_reference of Graded.Kernel_request.reference
  | Theorem_reference of Graded.Kernel_request.reference
  | Theorem_references of Graded.Kernel_request.reference list

val references : value -> Graded.Kernel_request.reference list

val resolve : ?cancelled:(unit -> bool) -> service:Graded.Kernel_service.t -> theory:Graded.Theory.t ->
  Graded.Ocaml_fragment.quotation -> (value, Graded.Diagnostic.t) result
