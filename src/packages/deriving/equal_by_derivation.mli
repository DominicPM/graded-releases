(** The test of a datatype's container interface, [T.equal_by], made with
    the datatype's derived equality, by which a datatype stored in it
    derives its own equality in turn. *)

type derived = {
  constant : Kernel.term;
      (** [T.equal_by : (α → β → τ) → T α → T β → τ], for [α] the
          interface's live parameter and [τ] the type of the class's test. *)
  laws : Kernel.thm list;
      (** [T.equal_by_map], [⊢ ∀xs r f ys. equal_by r (map f xs) ys =
          equal_by (λx y. r (f x) y) xs ys], and [T.equal_by_reflects],
          [⊢ ∀xs r ys. (∀x. member x xs ⇒ ∀y. reflection (r x y) = (x = y))
          ⇒ reflection (equal_by r xs ys) = (xs = ys)], the laws by which a
          datatype stored in [T] derives its equality. *)
  facts : (Ident.t * Kernel.thm list * Attribute.t list) list;
      (** The facts to publish: the equations [T.equal_by.simps], which
          join the simplifier, and the two laws. *)
}

val derive :
  Environment.t -> bound:World.t -> name:Ident.t -> Datatype.t -> Literal_equality.Vocabulary.t ->
  field_test:(Kernel.simple_type -> Kernel.term option) -> Derivation_handler.container -> derived option
(** [derive environment ~bound ~name datatype vocabulary ~field_test
    container] defines [name.equal_by] by structural recursion on its
    second argument, analysing the third with [T.case] as the derived
    equality does: a value of the live parameter is tested by the given
    test, a field of a fixed type by [field_test] at it, the class's test
    at an instance needing no context, a recursive field by the test
    itself, and a nested one by its container's recorded test, through the
    images of its map as structural recursion requires; the equations are
    then restated as written. The laws are proved by induction on the
    second argument and cases on the third, the map law through the
    composition and congruence of the nested containers' maps, the
    reflection through their recorded tests' reflection. [None], declaring
    nothing, when a field has no test: a fixed field whose instance needs a
    context or is missing, a field holding the live parameter inside
    another type, or a nested argument whose container records no test. *)
