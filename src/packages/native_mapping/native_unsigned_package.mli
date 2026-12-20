(** Unsigned source packages are one nominal provider in the general catalog.
    Registration does not select a target or admit native execution. *)
val pack : Native_mapping_registry.entry -> Target_mapping_package.t
val project : Target_mapping_package.t -> Native_mapping_registry.entry option
(** Nominal projection only; consumers must revalidate against their current
    signature/world and select the actual backend request separately. *)

val pack_family : Native_mapping_registry.family -> Target_mapping_package.t
val project_family : Target_mapping_package.t -> Native_mapping_registry.family option
(** A second nominal provider for view families. Its description closes the
    family's maps over their class dictionaries; consumers instantiate a family
    at each actual source type and select storage for the resulting entry. *)
