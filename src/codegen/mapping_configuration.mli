(** Resolve visible profile names to actual typed mapping packages. *)
val resolve : ?control:Graded.Search_control.t -> ?base:Mapping.t -> ?world:Graded.World.t -> ?backend:string ->
  ?capacity:(storage_bits:int -> int option) -> Graded.Theory.t -> Profile.target -> (Mapping.t, Problem.t list) result
(** Operation keys accept [name : type], using the normal type parser and
    nominal namespace. Bare names retain their original declaration schemes.
    Invalid names and instances are diagnosed at the selector key; contracts
    retain their separate binding ranges. Parsing and matching observe the
    supplied request control. Duplicate source aliases conflict after resolution.
    The initial representation type-name
    syntax selects nullary source types; instantiated representations remain
    available through the typed library API. No external contract is turned
    into a theorem or source-world admission. An oracle selection is refused
    unless its constant is declared with [[oracle]]. Source package selections use the
    generic catalog, require an actual compatibility-profile [backend], and
    revalidate their evidence in [world]. A datatype, natural or array presentation
    must declare a target for the backend. Each unsigned package's container is the first
    requested one whose [capacity], the backend's own, holds its width; a view
    family is kept as a family and instantiated by the planner at each actual
    source type it covers. Unknown providers fail without a printed-name or
    registry fallback. *)

val assemble : ?control:Graded.Search_control.t -> ?base:Mapping.t -> ?world:Graded.World.t -> ?backend:string ->
  ?capacity:(storage_bits:int -> int option) -> Graded.Theory.t ->
  Profile.target -> (Mapping.t * Profile.target, Problem.t list) result
(** Resolve once, returning the exact selection and a target whose mapping
    settings have been consumed. Layout and toolchain metadata are unchanged.
    Supply the selection to [Plan.build] and the returned target to generation;
    later stages never resolve or merge mappings again. *)

val pending : ?control:Graded.Search_control.t -> Profile.target -> Problem.t list
(** Located refusal of unconsumed mapping or quotient-law settings, even when
    another selection is already present. This performs no resolution. *)
