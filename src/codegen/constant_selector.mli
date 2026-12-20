(** Ordinary nominal constant selection, optionally at an exact type instance.
    Selection supplies no equations, operational evidence or target contract. *)
type t

val resolve : ?control:Graded.Search_control.t -> source_code:Problem.code -> instance_code:Problem.code ->
  ?source:Graded.Source.range -> Graded.Theory.t -> string -> (t, Problem.t list) result
(** Bare names retain their declaration schemes. [name : type] elaborates the
    name at the type with the checked theory's ordinary parser and namespace,
    exactly as a source term: an exact instance of the resolved declaration,
    applied to the closed dictionaries of its class constraints at that
    instance, if it has any, so the type is the one the declaration's values
    have in source. Diagnostics point at [source] when supplied. Cancellation
    and resource exhaustion propagate through the supplied request control. *)

val constant : t -> Graded.Kernel.term
(** The selected term: a constant, or, for an annotated selector of a
    declaration with class constraints, the constant applied to its
    dictionaries. *)

val matches : t -> Graded.Kernel.term -> bool
(** Annotated selectors match the actual typed term. Bare selectors match any
    instance of the same kernel declaration, using nominal symbol identity,
    including the declaration specialised at a closed dictionary prefix. *)
