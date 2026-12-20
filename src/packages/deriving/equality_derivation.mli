(** [structural_equality]: the derivation of a class of decidable equality.

    The class must have one method [m : α → α → τ], no superclasses, and one
    law [reflection (m x y) = (x = y)]. A [derivation] declaration binds
    the roles [truth] and [falsity], two values of [τ], [conjunction],
    of type [τ → τ → τ], and [reflection], of type [τ → prop], and cites
    facts that rewrite [reflection truth] to [⊤], [reflection falsity] to
    [⊥] and [reflection (conjunction a b)] to [reflection a ∧ reflection b].
    Each is found by its shape, so the handler applies to any class and
    vocabulary of this shape and to none by its name. The checked
    vocabulary records the method and the law beside them.

    At a datatype [T] whose fields have instances of the class, it declares
    the instance [C_T] with local test [C_T.m], publishes [C_T.m.simps] and
    the equations [C_T.simps] stated with the method, which join the
    simplifier, and returns the instance for the class package's
    publication. Two forms are made:

    - For an enumeration, a datatype whose constructors take no arguments,
      the test compares indices, [m x y = m (T.index x) (T.index y)], with
      the instance at ℕ in scope, and the law follows from
      [T.index_injective]. There is then no quadratic set of equations:
      [C_T.simps] is a procedure evaluating the comparison of two
      constructors a term needs, with the indices, which are numerals,
      computed to successor form for the test at ℕ, and [C_T.m.simps] one
      evaluating it through the local test [C_T.m], whose definition is
      then no simplification rule. Where the deriving theory cannot
      evaluate a comparison, [C_T.simps] is instead one equation for each
      constructor on the left, [m c_i y = m (T.index c_i) (T.index y)].
    - Otherwise the test is defined by structural recursion on its first
      argument with one equation for each constructor, analysing the
      second argument with [T.case]: the matching constructor conjoins the
      tests of the fields, non-recursive fields first, at their own
      instances and at [C_T.m] for the recursive ones; every other
      constructor gives [falsity]. The law is proved by induction on the
      first argument and cases on the second, rewriting with the
      equations, [T.case.simps], the vocabulary facts, the class's law at
      the field instances, [T.injective] and [T.distinct].

    A field [ts] storing the datatype in a container is compared through
    the container's recorded test, [equal_by (C_T.m d) ts us]. The test is
    defined through the tests of the images of the container's map,
    [equal_by (λg b. g b) (map (λt u. C_T.m d t u) ts) us], as structural
    recursion requires, and the equations are restated as written by
    simplification with the laws recorded with [equal_by]; the law's case
    is closed from the induction hypothesis, which holds of the stored
    values through the container's universal predicate, and the recorded
    reflection of [equal_by]. A container that records no test is refused,
    naming it.

    A datatype whose request also registers its container interface
    records its own test of its elements with it, [T.equal_by]
    ({!Equal_by_derivation}), unless the request adopts one.

    The instance's context is inferred by {!Derivation_constraints}. Its
    grade is the join of the grades of the field instances, and a field
    instance beyond the requested bound is named in the refusal. *)

include Derivation_handler.S

val comparison_procedure :
  Environment.t -> constructors:Kernel.term list -> equations:Kernel.thm -> Simp.simpset -> Conversion.conversion
(** The procedure [C_T.simps] of an enumeration with these constructors,
    which evaluates the comparison of two of them a term needs by the
    environment's simplifier, from the equations [C_T.simps] stated at the
    first argument, as the derivation registers it. *)
