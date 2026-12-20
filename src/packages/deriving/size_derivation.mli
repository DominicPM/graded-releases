(** [structural_size]: the size of a value of a datatype, counted in
    constructors.

    A [derivation] declaration binds [plus], of type [ν → ν → ν], and
    [less], of type [ν → prop] after two arguments of [ν], where [ν] is a
    registered datatype of the natural numbers' shape: two constructors, one
    without fields, its zero, and one whose only field is recursive, its
    successor [S]. It cites facts from which the handler proves, by
    simplification and search with those facts alone, the four statements

    - [m < S (m + n)],
    - [m < S n ⇒ m < S (p + n)],
    - [m < S m],
    - [m < S n ⇒ m < S (n + p)],

    writing [+] for [plus] and [<] for [less]; a statement it cannot prove
    is named in the refusal. The handler recognises the vocabulary by these
    shapes, never by its library names.

    At a datatype [T] it defines, by structural recursion,

    - [T.size (C x₁ … xₙ) = S (s₁ + (s₂ + … + sₘ))],

    where [s₁], …, [sₘ] are the summands of the recursive and nested fields
    of [C] in order: [T.size r] for a recursive field [r], and for a field
    [ts] that stores the datatype in a container, [total (map T.size ts)],
    the container's recorded total of the sizes of the values it stores. A
    constructor with one summand has [S s₁] and one with none the successor
    of the zero. Fields of any other type, a type
    parameter among them, count nothing. It publishes the equations as
    [T.size.simps], which join the simplifier, and [T.size_child], one fact
    [T.size rⱼ < T.size (C x₁ … xₙ)] for each recursive field of each
    constructor, and [T.size_member], one fact
    [member t ts ⇒ T.size t < T.size (C x₁ … xₙ)] for each nested field,
    built from the four statements above without search. The total's law
    [member n v ⇒ n < S (total v)] is proved by short search from the facts
    recorded with it, and a container without a total, or whose facts do
    not prove that law, is refused. The size is the measure of a
    [termination relation (measure size)] clause for a function whose
    recursive calls take a value apart at any depth.

    A request adopting an existing operation is refused. The grade is that of the
    cited facts, refused beyond the requested bound. *)

include Derivation_handler.S
