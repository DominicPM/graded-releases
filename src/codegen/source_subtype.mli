(** Comprehension types and their checked elements in source programs.
    Recognition is by kernel identity and theorem shape, never by name; it
    grants no native representation or execution authority. *)

val find : Graded.Theory.t -> Graded.Kernel.simple_type -> Graded.Subtype.t option
(** The comprehension a type instantiates, with its laws at that instance.
    Only a comprehension no other package claims qualifies: datatypes and
    structures, codata and quotients, which are presented by their
    representatives, are refused here, as is a type constructor whose name
    the theory's signature gives another identity. A class's dictionary type
    is the comprehension of the lawful bundles of its operations, and
    qualifies. *)

val declared : Graded.Theory.t -> Graded.Kernel.simple_type -> Graded.Subtype.t option
(** {!find} at the comprehension's declared parameters. *)

val represent : Graded.Theory.t -> Graded.Kernel.term ->
  (Graded.Subtype.t * Graded.Kernel.term) option
(** [rep e] for the representation map of [e]'s comprehension type: that
    comprehension and [e]. A bare or over-applied [rep] is no match. *)

type restriction = private {
  subtype : Graded.Subtype.t;
  element : Graded.Kernel.term;  (** The source element [f a₁ … aₙ]. *)
  value : Graded.Kernel.term;    (** Its carrier value [c]. *)
  characterisation : Graded.Kernel.thm;  (** [⊢ rep (f a₁ … aₙ) = c]. *)
  membership : Graded.Kernel.thm;  (** [⊢ P c], from the range law. *)
}

val restrict : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?dispatch:(Graded.Kernel.term -> Graded.Kernel.thm option) -> Graded.Theory.t -> Graded.Kernel.term -> restriction option
(** Recognise a saturated call [f a₁ … aₙ] (the constant itself when
    [n = 0]) of a constant whose result type is a comprehension and whose
    kernel specification has exactly the shape
    [⊢ ∀x₁ … xₙ. rep (f x₁ … xₙ) = e], with distinct variables, at the call's
    type instance. The characterisation is that theorem at the arguments, and
    membership follows from it by the comprehension's range law. Evidence
    outside the signature or above the world is no match. Characterisations
    with hypotheses are not yet recognised; their discharge from guards in
    scope is the consumer's concern. [dispatch e], when it gives
    [⊢ e = e'], rewrites the value to [e'] by transitivity; consumers pass the
    canonical instance computations of {!Source_normalisation.dispatch_conversion}. *)

val validate : ?world:Graded.World.t -> Graded.Theory.t -> guards:Graded.Kernel.term list ->
  element:Graded.Kernel.term -> value:Graded.Kernel.term ->
  characterisation:Graded.Kernel.thm -> membership:Graded.Kernel.thm -> (unit, Problem.t list) result
(** Recheck a restriction's two theorems, however it was obtained: their
    conclusions against the element, value and instance laws, their
    signature and world, that their variables are the element's, and that
    every hypothesis is one of [guards]. *)
