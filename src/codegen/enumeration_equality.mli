(** Checked equality tests of enumerations, which a target runs as its own
    equality.

    An enumeration is a datatype without parameters whose constructors take
    no arguments. A test [f : T → T → bool] of such a datatype is admitted
    when a checked instance law states [∀x y. r (f x y) = (x = y)], where [r]
    is the reflection of the selected presentation of [bool] as the
    target's own Boolean: the test then decides exactly constructor
    identity, which a target's equality on its own Boolean or on a
    generated fieldless enumeration also decides. That a target's equality
    behaves so is a property of the target, not a checked theorem. Nothing
    is keyed on a library name: the class registry's instance laws and the
    datatype registry's enumerations are the only sources. *)

type t = private {
  test : Graded.Kernel.term;
  (** The closed test, a constant of type [T → T → bool]. *)
  enumeration : Graded.Kernel.simple_type;
  law : Graded.Kernel.thm;
  (** [⊢ ∀x y. r (test x y) = (x = y)]. *)
}

val find : Mapping_entry.context -> Mapping.t -> Graded.Theory.t -> (t list, Problem.t list) result
(** The admitted tests of the enumerations the theory sees, from the laws
    of its declared instances. With no selected presentation of [bool] as a
    target Boolean nothing is admitted. An enumeration with a selected
    presentation other than the target's own Boolean is left out, since its
    target equality need not be constructor identity. *)

val validate : Mapping_entry.context -> Mapping.t -> Graded.Theory.t -> t -> (unit, Problem.t list) result
(** Recheck one admitted test against the current selected presentations:
    its law must still state the reflection of equality through the selected
    Boolean presentation, at an enumeration whose presentation agrees. *)
