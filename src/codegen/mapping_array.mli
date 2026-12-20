(** The checked array presentation in the general mapping collection. It
    presents a datatype wrapping a list as the target's own growable array,
    keeps its wrapping constructor as the conversion from the list it views,
    and binds the operations a backend implements natively to their checked
    list-view laws. It grants no execution authority: the speed and failure
    behaviour of the target's arrays remain assumptions of its profile. *)
type view

val pack : ?selection:Graded.Source.range -> Graded.Native_array_package.entry ->
  Graded.Native_array_package.target -> Mapping_entry.t
(** Retain the immutable source package and the backend's declaration of it.
    Packing performs no admission. *)

val project : Mapping_entry.t -> view option
(** Nominal provider recognition only; success does not validate a package. *)

val entry : view -> Graded.Native_array_package.entry
val target : view -> Graded.Native_array_package.target

type instance = {
  wrap : Graded.Kernel.term;  (** The wrapping constructor at the actual type. *)
  operations : (Graded.Native_array_package.role * Graded.Kernel.term) list;
      (** The law-bound operations at the actual type, in role order. *)
  none : Graded.Kernel.term option;
  some : Graded.Kernel.term option;
      (** The option constructors of the index law, at their declared scheme. *)
}

val find : Mapping_entry.context -> Mapping.t -> Graded.Kernel.simple_type -> (instance option, Problem.t list) result
(** The presentation of an actual type: that of the one selected array
    presentation whose source type it instantiates, revalidated in the current
    signature and world, at the type. No match gives [None]; two matching
    presentations are a conflict. *)

val views : Mapping_entry.context -> Mapping.t -> (view list, Problem.t list) result
(** Every selected array presentation, each revalidated. *)
