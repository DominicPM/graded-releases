(** [finite_enumeration]: the derivation of a class of finite index types.

    The class must have no superclasses, one method [m : F α], a finite set
    of its parameter, and one law [elements m = univ]. A [derivation]
    declaration binds no roles; it cites the specifications of the
    finite-set operations, [elements (singleton x) = {x}],
    [elements (union s t) = elements s ∪ elements t] and
    [elements (image f s) = f[elements s]], extensionality of sets,
    [(s = t) = (∀x. x ∈ s ⇔ x ∈ t)], and the membership laws of the
    universe, a singleton, a union and an image. The union and the image
    take a dictionary of one class deciding equality, which is why they are
    recognised from their specifications rather than bound by name: their
    class contexts leave the type of a bare binding undetermined. The
    handler recognises the class, the operations and the facts by these
    shapes alone, never by their names.

    At a datatype [T] it declares the instance [finite_index_T] with the
    local constant [finite_index_T.m], the union, in declaration order, of
    one set for each constructor: the singleton of a constructor without
    fields, and for a constructor with fields the image of the constructor,
    uncurried over the right-nested product of its fields, of the class's
    method at that product. The instance at the product is found by
    dictionary resolution; a constructor whose product has none is refused,
    naming the type. Unions and images need the equality instance at [T],
    which must be derived or imported first; a datatype of one constructor
    without fields needs none. A recursive or nested datatype is refused,
    since it has no finite set of all its values, and so is a datatype
    without constructors, as no operation is cited for the empty set.

    The law is proved by extensionality and cases on the value: each
    constructor's value is shown to lie in its own set of the union, an
    image with the tuple of the value's fields as the explicit witness
    built here rather than found by search, and so in the universe. The
    instance's context is inferred by {!Derivation_constraints}; an instance
    used beyond the requested bound is refused. It publishes
    [finite_index_T.m.def]. *)

include Derivation_handler.S
