(** Relation calculations and fact accumulation are distinct scoped states. *)
type t

val kind : t -> [ `Empty | `Relation | `Collection ]

val empty : t
val facts : t -> Kernel.thm list
(** The accumulated proofs, for observations and explicit chaining. *)

val moreover : ?command:string -> t -> Kernel.thm list -> t
(** Append a nonempty fact bundle. Reject an active relation calculation.
    [command], [moreover] by default, names the step in the rejection. *)

val also : control:Search_control.t -> bound:World.t -> available:Kernel.thm list ->
  ?dictionaries:Dictionary_matching.dictionaries -> ?explicit:Kernel.thm list -> Calculation_rules.t -> t -> Kernel.thm list -> t
(** Compose one relation proof, or begin a calculation. Reject a fact collection. *)
