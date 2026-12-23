(** External observation contracts for registered codata instances.

    Source registry identities and laws are checked. The external target
    implementation remains an assumption and is not certified by those laws.
    A host carrier must denote source values with total, pure observations;
    observations and any target Clone must preserve their denotations. Observer
    functions are curried in OCaml and uncurried in Rust. *)

type observer = {source : Graded.Kernel.term; target : string list}
(** A source observation of the codata type, and the target function that
    implements it, as a path. *)

type t
(** A checked external instance of one codata type. *)

val make : ?world:Graded.World.t -> Graded.Theory.t -> backend:string -> source_type:Graded.Kernel.simple_type ->
  target_type:string list -> observers:observer list -> contract:External_contract.t ->
  (Mapping_entry.t, Problem.t list) result
(** Build a candidate for one exact codata instance. Every observation of that
    instance must occur exactly once. [backend], the identifier of a backend
    in the registry, fixes the native ABI; every other backend must refuse the
    entry. The contract must specify a total, pure,
    observationally coherent carrier and observer implementation. This does not
    authorize construction or corecursion in native code. *)

val project : Mapping_entry.t -> t option
(** The codata instance a mapping entry carries, if it is one. *)

val backend : t -> string
(** The backend whose ABI the instance is for. *)

val observers : t -> observer list
(** Every observation of the type with its implementation. *)

val source_type : t -> Graded.Kernel.simple_type
(** The codata type, at the instance. *)

val target_type : t -> string list
(** The path of the host carrier type. *)

val observer : t -> Graded.Kernel.term -> string list option
(** The implementation of one source observation, if the instance has it. *)

val contract : t -> External_contract.t
(** The external assumption that the carrier and observers satisfy the
    observation contract above. *)

val first_order_boundary : ?control:Graded.Search_control.t ->
  codata:(Graded.Kernel.simple_type -> bool) -> represented:(Graded.Kernel.simple_type -> bool) ->
  Graded.Kernel.simple_type -> bool
(** Ground first-order observer boundaries permit selected codata carriers and
    exclude other external representation conversions. *)
