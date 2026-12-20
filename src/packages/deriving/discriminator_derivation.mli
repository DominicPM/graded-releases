(** [discriminators]: a test of each constructor of a datatype.

    A [derivation] declaration binds [truth] and [falsity], of one type [β],
    and [reflection], of type [β → prop], citing facts that rewrite
    [reflection truth] to [⊤] and [reflection falsity] to [⊥]. The handler
    recognises the vocabulary by these shapes, never by its library names.

    At a datatype [T] it defines, for each constructor [C], the
    discriminator [T.is_c : T → β], named [is_] and the constructor in
    lower snake case, [T.is_read_memory] for [ReadMemory], by its
    equations at the constructors,

    - [T.is_c (C x₁ … xₙ) = truth],
    - [T.is_c (D y₁ … yₘ) = falsity] for every other constructor [D],

    published as [T.is_c.simps], which join the simplifier, and proves
    [T.is_c_iff], [∀t. reflection (T.is_c t) ⇔ (∃x₁ … xₙ. t = C x₁ … xₙ)],
    by cases on [t] from the equations and the datatype's injectivity and
    distinctness. Constructors that spell one name, as [ABC] and [Abc] do,
    are numbered past every name already spelt, by
    {!Constructor_name.prefixed}: [is_abc1] and [is_abc2]. A Boolean
    discriminator is a test that guards and filters can use and that code
    generation runs.

    The discriminators are asked for rather than declared with every
    datatype, as there are as many equations as the square of the
    constructors. An enumeration is refused, its constructors being told
    apart by its equality, [x == C], as is a datatype of one constructor and
    a request adopting existing operations. The grade is that of the cited
    facts, refused beyond the requested bound. *)

include Derivation_handler.S
