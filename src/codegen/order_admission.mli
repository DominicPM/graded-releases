(** Native orders admitted for derived representation orders.

    The [lexicographic_order] derivation orders a datatype by its
    representation: constructors in their declared order, then the fields of
    one constructor from left to right, each by its own instance of the
    derived class. A target's structural order on enumerations, records and
    tuples compares in the same way, by variant index and then by fields in
    declaration order, and its own Boolean, optional and sequence types order
    as source declarations do whose false, absent or empty constructor comes
    first. So a target's structural order may stand for the derived one
    exactly when every field's own order agrees with its source instance.

    This module decides that agreement from checked metadata alone: the
    derivation registry, never a library name, says which datatypes have the
    derived order, and the selected natural presentation's comparison law
    says when the naturals' instance is the target's comparison. That a
    target's structural order and its natural model's comparison behave as
    described is a property of the target, not a checked theorem; a backend
    that consumes the admission names it among its assumptions. *)

val agreeing : ?control:Graded.Search_control.t -> natural:bool -> Functional_native.input -> Datatype_layout.t ->
  Datatype_layout.group list
(** The greatest set of laid-out groups whose target structural order agrees
    with the derived representation order. A group belongs to it when the
    one class registered with the [lexicographic_order] handler was derived
    at its declaration, its representation lists the constructors in their
    declared order (a native Boolean, option or list presentation needs its
    false, absent or empty constructor first), and every field of every
    constructor is a type parameter, a datatype of a group in the set, or
    the naturals when [natural] says the backend presents them natively and
    the selected natural presentation's comparison is the operation of the
    class's canonical instance at the naturals. A type parameter is ordered
    by its own instance, which the derived instance takes from its context
    and a target takes from a bound on the parameter, so a group shared by
    several instances also needs each actual instance's arguments to agree.
    Machine words, callables, codata, quotients and every other field refuse
    a group, and so, in turn, do the groups that store it. Several
    registrations with the handler admit nothing, since a field's order
    would be ambiguous. *)
