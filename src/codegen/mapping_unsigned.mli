(** Checked unsigned source views in the general mapping collection. These views
    establish representation laws, never operation or execution authority. *)
type view

val pack : ?selection:Graded.Source.range ->
  Graded.Native_mapping_registry.entry -> Graded.Native_mapping_registry.target -> Mapping_entry.t
(** Retain the immutable source package and exact target request. Packing performs
    no admission. Declaration and profile-selection locations remain separate. *)

val project : Mapping_entry.t -> view option
(** Nominal provider recognition only; success does not validate a source view. *)

val entry : view -> Graded.Native_mapping_registry.entry
val target : view -> Graded.Native_mapping_registry.target

val resolve : Mapping_entry.context -> Mapping.t -> Graded.Kernel.simple_type ->
  (view option, Problem.t list) result
(** Query the exact source type and revalidate the recognized package in the
    current signature and world, including the stored target request. Unknown
    providers return [None]; a relevant invalid package returns an error.
    This checks the selected entry, not the rest of the mapping collection.
    Consumers must also validate the complete mapping collection and separately
    check their own backend and storage capabilities.
    No constructors, literals, calls, arithmetic or native semantics are admitted. *)

val pack_family : ?selection:Graded.Source.range -> ?capacity:(storage_bits:int -> int option) -> backend:string ->
  Graded.Native_mapping_registry.family -> Mapping_entry.family
(** A view family for one backend. Each ground instance of its source type is
    instantiated in the family's declaring theory, which must be in the import
    closure, and gets the first requested container whose [capacity] holds its
    width. Failures are located at the selection: [export.mapping.width] for a
    width that does not evaluate to a provable numeral, [export.mapping.storage]
    when no container holds it, and [export.mapping.family] for a missing
    declaring theory or class dictionary. *)
