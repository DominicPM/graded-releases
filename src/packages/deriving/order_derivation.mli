(** [lexicographic_order]: the derivation of a class of decidable orders.

    The class must have one superclass, one method [m : α → α → τ] and one
    law [reflection (m x y) = le x y], where [le] is the one method of the
    root of its superclass chain, a relation; the classes between them may
    add laws but no methods, and each extends at most one other. A
    [derivation] declaration binds [truth] and [falsity], the two
    constructors of the datatype [τ], [conjunction] and [disjunction], of
    type [τ → τ → τ], [negation], of type [τ → τ], and [reflection], of type
    [τ → prop], and cites facts that rewrite [reflection truth] to [⊤],
    [reflection falsity] to [⊥], and the reflections of the three
    operations to [∧], [∨] and [¬] of the reflections. The handler
    recognises the class and the facts by these shapes alone, never by
    their names.

    At a datatype [T] it declares the whole chain of instances together,
    from the root up, as [preorder_T], [order_T], [linear_order_T] and
    [decidable_order_T] are for the library's classes: the local comparison
    [C_T.m] and the local relation [R_T.le x y = reflection (C_T.m x y)],
    where [C] is the class and [R] the root. It refuses when any instance of
    the chain is already declared at [T], since the derived order would not
    agree with it.

    The order is a representation order: it compares constructors in their
    declared order, and then the fields of one constructor from left to
    right, which is useful for sorting and code generation and carries no
    further meaning. It takes two forms:

    - An enumeration's comparison is the class's comparison of the indices
      of the constructors, [m x y = m (T.index x) (T.index y)], with the
      instance at ℕ in scope, and every law of the chain is proved at ℕ and
      carried back through [T.index_injective]. The grade is that of the
      instance at ℕ, refused beyond the requested bound.
    - Any other datatype is compared through [C_T.lexicographic x y s], the
      truth value of "[x] precedes [y], or they are equal and [s] holds",
      defined by structural recursion on [x] with [T.case] on [y]: an earlier
      constructor gives [truth], a later one [falsity], and the same
      constructor compares its fields in turn, a field strictly below
      deciding, one above refuting and an equal one deferring to the rest,
      down to [s]. A field is compared by the method at its own instance,
      found by dictionary resolution, as [¬(y ≤ x) ∨ (x ≤ y ∧ rest)], and
      a recursive field by the one call [C_T.lexicographic x y rest], which
      passes the comparison of the rest to the recursion and keeps it
      structural. So a comparison compares each pair of corresponding
      subterms at most once, and two lists cost time linear in their common
      prefix. A field storing the datatype in a container is compared by the
      container's recorded comparison [compare_by C_T.lexicographic ts us
      rest], which likewise passes the comparison of the rest to that of
      each element; it is defined through the comparisons of the images of
      the container's map with complete calls, [compare_by (λg b s. g b s)
      (map (λt u s. C_T.lexicographic t u s) ts) us rest], and the equations
      are restated as written by the recorded equations of the comparison.
      A container that records no comparison is refused, naming it.
      The comparison is [C_T.m x y = C_T.lexicographic x y truth]. Its laws
      (monotonicity in [s], reflexivity, transitivity, trichotomy and
      antisymmetry), each stated for every settling value, are proved by
      induction on [x] and cases on the other
      arguments: distinct constructors by rewriting alone, and the same
      constructor by a chain of steps, one for each field, so that the
      [k³] cases of transitivity cost one rewrite each and the proof of a
      constructor grows linearly with its fields. At a field of an ordered
      type the step is propositional, proved once and instantiated with the
      laws of the field's instance; at a recursive field it is the
      induction hypothesis at the rest; and at a field in a container, the
      law of the container's comparison, which follows from the induction
      hypothesis at the stored values, through the container's universal
      predicate, by the recorded law whose first premise is the law of the
      elements. Every automated step
      runs under a fixed work budget. The instances' context is inferred by
      {!Derivation_constraints}; a field of a type without an instance is
      refused, naming the type, as is a field instance beyond the requested
      bound. The instance is at the join of the grades of its field
      instances.

    It publishes [C_T.m.def], [R_T.le.def], and the equations [C_T.simps],
    which state the comparison and the order with the methods at the
    instances; for a datatype that is not an enumeration it also publishes
    the equations [C_T.lexicographic.simps]. Both sets of equations join the
    simplifier. *)

include Derivation_handler.S
