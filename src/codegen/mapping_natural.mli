(** The checked natural presentation in the general mapping collection. It
    binds the natural operations a backend implements natively to their
    checked laws, keeps [Zero] and [Suc] as the literal [0] and the successor,
    and grants no execution authority: the backend's arbitrary-precision
    runtime remains an assumption of its profile. *)
type view

val pack : ?selection:Graded.Source.range -> ?model:Natural_model.t -> Graded.Native_natural_package.entry ->
  Graded.Native_natural_package.target -> Mapping_entry.t
(** Retain the immutable source package and the backend's declaration of it.
    Packing performs no admission. *)

val project : Mapping_entry.t -> view option
(** Nominal provider recognition only; success does not validate a package. *)

val entry : view -> Graded.Native_natural_package.entry
val target : view -> Graded.Native_natural_package.target
val model : view -> Natural_model.t option
(** The separately contracted target model, if explicitly supplied. *)

val find : Mapping_entry.context -> Mapping.t -> (view option, Problem.t list) result
(** The selected natural presentation, revalidated in the current signature
    and world, or [None] when none is selected. *)
