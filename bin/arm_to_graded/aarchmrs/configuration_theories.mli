(** The Graded text of the configuration theories.

    Three theories describe the features of an Arm implementation:
    {ul
    {- [PREFIX.Features]: one record per group of features, in a namespace
       [Fields], the record [features] of all of them, and an accessor
       [implements_NAME : features → bool] for every feature and version;}
    {- [PREFIX.Constraints]: a predicate [valid_GROUP_features] for the
       feature constraints that the features of each group state, and their
       conjunction [valid_features];}
    {- [PREFIX.LAST], where [LAST] is the last component of the prefix: the
       umbrella of the directory, exporting the other two.}} *)

(** The text of the features theory, for the table's rows and the release
    of Features.json they were checked against. *)
val features_theory : prefix:string -> release:string -> Feature_table.row list -> string

(** The text of the constraints theory. Each distinct feature constraint
    appears once, under the group of the first feature that states it. A
    parameter or constraint that names a feature missing from the table
    fails. *)
val constraints_theory : prefix:string -> Feature_table.row list -> Feature_constraints.file -> string

(** The text of the umbrella theory. *)
val umbrella_theory : prefix:string -> string

(** The last component of a theory path. *)
val last_component : string -> string

(** The number of distinct feature constraints and of implementation
    constraints in a file. *)
val counts : Feature_constraints.file -> int * int
