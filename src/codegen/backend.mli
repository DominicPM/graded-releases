(** Open registry of backend planning and documentation implementations.
    Backend state is private to one export; registration changes no theory
    or process-global configuration. *)

module type S = sig
  type settings
  (** The backend's settings, read from a target's options. *)

  val id : string
  (** The backend's name in profiles and targets, such as ["ocaml"]. *)

  val profiles : Compatibility.t list
  (** The compiler profiles the backend generates for, each naming it. *)

  val toolchain : Toolchain.driver
  (** How to find and probe the backend's compiler. *)

  val settings : profile:Compatibility.t ->
    (string * Graded_wire.Json.t) list -> (settings, Problem.t list) result
  (** Configure this export against its selected compiler/edition profile.
      Backends can choose representations and serialization rules per profile
      without changing frontend dispatch or process-global state. *)

  val requirements : profile:Compatibility.t -> Graded.Code_registry.entry -> string list
  (** The capabilities of a profile that a registered code entry needs,
      such as ["algebraic-data"] and ["polymorphism"]; {!Compatibility.require}
      refuses a profile that lacks one. *)

  val reserved : string list
  (** The identifiers that no generated name may be: the target language's
      keywords and the names its prelude brings into scope. *)

  val unsigned_capacity : profile:Compatibility.t -> storage_bits:int -> int option
  (** The widest logical unsigned width that a [storage_bits] container holds
      under [profile], or [None] when the profile has no such container. A
      container ladder in a mapping family selects the first container whose
      capacity reaches the width, without dispatching on the backend. *)

  val document : settings -> linker:Doc_ir.linker -> Doc_ir.t -> Doc_ir.rendering
  (** Render a source documentation block in the target's comment syntax,
      resolving cross-references through [linker]. *)

  val generator : (module Generator.S with type settings = settings) option
  (** One general typed generator; all checked source specializations share it.
      Planning-only backends may omit it. Its native AST remains private. *)
end

type t
(** The registered backends, by name. *)

val empty : t
(** No backend. *)

val register : t -> (module S) -> t
(** Duplicate backend/profile identifiers fail. A profile must name the
    backend actually registering it. *)

val find : t -> string -> (module S) option
(** The backend registered under a name. *)

val profile : t -> string -> Compatibility.t option
(** The compatibility profile with this identifier, of any registered backend. *)

val names : t -> string list
(** The registered backends' names. *)

val defaults : t
(** The OCaml and Rust backends. *)
