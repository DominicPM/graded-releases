(** Checked datatype presentations in the general mapping collection. A
    presentation keeps the source constructors, presenting them through the
    target's own Boolean, option, list or tuple, and grants no operation or
    execution authority. *)
type view

val pack : ?selection:Graded.Source.range -> Graded.Native_datatype_package.entry ->
  Graded.Native_datatype_package.target -> Mapping_entry.t
(** Retain the immutable source package and the backend's declaration of it.
    Packing performs no admission. *)

val project : Mapping_entry.t -> view option
(** Nominal provider recognition only; success does not validate a package. *)

val entry : view -> Graded.Native_datatype_package.entry
val target : view -> Graded.Native_datatype_package.target

val connectives : Mapping_entry.context -> Mapping.t ->
  ((Graded.Native_datatype_package.connective * Graded.Kernel.term * Graded.Kernel.thm) list, Problem.t list) result
(** The connectives the selected Boolean presentations bind, each with the
    operation its law describes and the law theorem, in selection and
    connective order. Each presentation that binds one is revalidated in the
    current signature and world first. *)

val find : Mapping_entry.context -> Mapping.t -> Graded.Kernel.simple_type ->
  (Graded.Native_datatype_package.presentation option, Problem.t list) result
(** The presentation of an actual type: that of the one selected presentation
    whose source type it instantiates, revalidated in the current signature and
    world, with its constructors instantiated at the type. No match gives
    [None]; two matching presentations are a conflict. *)

val scans : Mapping_entry.context -> Mapping.t ->
  ((Graded.Native_datatype_package.scan * Graded.Kernel.term * Graded.Kernel.thm) list, Problem.t list) result
(** The scans the selected list presentations bind, each with the operation
    its law describes and the law theorem, in selection and scan order. Each
    presentation that binds one is revalidated in the current signature and
    world first; its scans are bound only where a selected presentation
    presents the Boolean they answer in with the same truth values. *)

val alternatives : Mapping_entry.context -> Mapping.t ->
  ((Graded.Kernel.term * Graded.Kernel.thm) list, Problem.t list) result
(** The alternatives the selected option presentations bind, each the
    operation its law describes, with the law theorem, in selection order.
    Each presentation that binds one is revalidated in the current signature
    and world first. *)
