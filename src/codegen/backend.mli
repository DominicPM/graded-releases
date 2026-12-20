(** Open registry of backend planning and documentation implementations.
    Backend state is private to one export; registration changes no theory
    or process-global configuration. *)

module type S = sig
  type settings
  val id : string
  val profiles : Compatibility.t list
  val toolchain : Toolchain.driver
  val settings : profile:Compatibility.t ->
    (string * Graded_wire.Json.t) list -> (settings, Problem.t list) result
  (** Configure this export against its selected compiler/edition profile.
      Backends can choose representations and serialization rules per profile
      without changing frontend dispatch or process-global state. *)

  val requirements : profile:Compatibility.t -> Graded.Code_registry.entry -> string list
  val reserved : string list
  val unsigned_capacity : profile:Compatibility.t -> storage_bits:int -> int option
  (** The widest logical unsigned width that a [storage_bits] container holds
      under [profile], or [None] when the profile has no such container. A
      container ladder in a mapping family selects the first container whose
      capacity reaches the width, without dispatching on the backend. *)

  val document : settings -> linker:Doc_ir.linker -> Doc_ir.t -> Doc_ir.rendering
  val generator : (module Generator.S with type settings = settings) option
  (** One general typed generator; all checked source specializations share it.
      Planning-only backends may omit it. Its native AST remains private. *)
end

type t
val empty : t
val register : t -> (module S) -> t
(** Duplicate backend/profile identifiers fail. A profile must name the
    backend actually registering it. *)

val find : t -> string -> (module S) option
val profile : t -> string -> Compatibility.t option
val names : t -> string list
val defaults : t
