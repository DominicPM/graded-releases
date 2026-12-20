(** Explicit target addition adapters, gated by current source correspondence.
    Neither kernel proofs nor this adapter certify target arithmetic semantics,
    compiler correctness, runtime execution or final serialized bytes. *)
type 'a t
val receipt : 'a t -> Unsigned_addition_reference.t
val target : 'a t -> Graded.Native_mapping_registry.target
val expression : 'a t -> 'a

val rust : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?implementations:Equation_bundle.selection -> ?contexts:Graded.Theory.t list ->
  Graded.Theory.t -> mappings:Mapping.t -> left:Rust_word.expression -> right:Rust_word.expression ->
  Unsigned_addition_reference.t -> (Rust_word.expression t, Problem.t list) result
val ocaml : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?implementations:Equation_bundle.selection -> ?contexts:Graded.Theory.t list ->
  Graded.Theory.t -> mappings:Mapping.t -> left:Ocaml_word.expression -> right:Ocaml_word.expression ->
  Unsigned_addition_reference.t -> (Ocaml_word.expression t, Problem.t list) result
(** Revalidate the complete mapping collection and exact selected source view
    under the same control, world and original implementation selection. Require
    the receipt's same immutable source package and the correct backend request,
    then reconstruct source correspondence before building an existing modular
    addition AST. The receipt and actual selected request remain inspectable.
    Operands are word expressions in source argument order, and both must use
    exactly the receipt's selected target storage. Input and result masking is
    owned by the word emitters; only their supported storage widths are
    accepted. The functional backends call this for every selected operation
    node, so each emitted addition revalidates its own receipt. *)
