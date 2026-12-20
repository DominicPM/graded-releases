(** [structural_choice]: the derivation of a class of types whose values a
    choice names.

    The class must have no superclasses, one method [m : δ → α] from a type
    not mentioning its parameter, and one law [∃d. m d = x]: every value is
    named by some argument. A [derivation] declaration binds the role
    [select] to a selection [α → list α → δ → α] of a listed value, and
    cites its law, [x ∈ values ⇒ ∃d. select fallback values d = x], and the
    membership law of a nonempty list, [x ∈ h # t ⇔ x = h ∨ x ∈ t]. The
    handler recognises the class, the selection and the facts by these
    shapes alone, never by their names; the list's constructors are those
    of the datatype of the [cons] the membership law mentions.

    At an enumeration [T] with constructors [c₀, …, cₙ] it declares the
    instance [m_T] with the local constant [m_T.m], defined by
    [m_T.m d = select c₀ [c₀; …; cₙ] d]. At a datatype of one constructor
    [c] with fields of types [σ₁, …, σₖ], it defines [m_T.m d] as [c]
    applied to the components of [m d] at the right-nested product of the
    field types, whose instance is found by dictionary resolution; a
    datatype whose product has none is refused, naming the type. Any other
    datatype, recursive, nested or of several constructors not all without
    fields, is refused.

    The law is proved by cases on the value, each with an explicit witness
    rather than by search: a constructor's membership of the list is built
    step by step from the membership law, and a record's argument is the
    one the law at the product gives for the tuple of its fields. The
    instance's context is inferred by {!Derivation_constraints}; an instance
    used beyond the requested bound is refused. It publishes
    [m_T.m.def]. *)

include Derivation_handler.S
