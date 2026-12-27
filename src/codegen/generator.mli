(** The general typed backend contract. Source specializations feed the same
    checked program and native generator; support is not proof authority. *)
module type S = sig
  type settings
  type program
  val policy : Layout.policy
  val default_file : string
  val datatype_name : string list -> string
  (** The target name of a type, spelling the components of its source name,
      such as a namespace and a basename, as one identifier. *)

  val constructor_name : Graded.Kernel.term -> string
  val polymorphic_datatypes : settings -> bool
      (** Allocate shared source schemes by default for this profile.
          Explicit instance layouts take precedence for their whole family. *)

  val separate_type_namespace : settings -> bool
      (** Type names may coincide with value and parameter names when the
          target has separate namespaces. Module namespaces remain backend-owned. *)

  val scoped_constructors : settings -> bool
      (** Each constructor is named through its type, as Rust's [Tree::Node],
          so constructors of different types never collide. Otherwise
          constructors share one namespace, and a declaration whose
          constructor names clash with another's is placed in its source
          namespace's module. *)

  val named_codata_cells : settings -> bool
      (** A codata value is a shared lazy cell of its layer, which the target
          names by a type alias of its own beside the layer. *)

  val comment : string list -> string
      (** An ordinary comment holding these lines in the target's syntax,
          ending in a newline, such as the header of a generated file. *)

  val documentation_destination : Layout.destination -> Doc_ir.destination
  val build : settings -> directory:string -> includes:string list -> edition:string option -> Native.artifact list ->
    (Native.command list, Problem.t list) result
  (** Shell-free compiler arguments for the generated units. Outputs must stay
      in the existing private [.graded-build] directory. [includes] are
      directories holding the compiled external modules the units name, such
      as a runtime's, searched after the units' own: OCaml interfaces, or
      Rust library crates, each [lib<name>.rlib] of which the units may name
      as the crate [name]. *)

  val runtime_directories : sdk:string -> string list
  (** The directories of a Graded SDK, the Dune [src] build directory, that
      hold the compiled runtime the target's units may name, such as the
      OCaml runtime's interfaces. Validation searches them after any given
      includes. *)

  val lower : ?control:Graded.Search_control.t -> ?on_event:(Functional_native.event -> unit) -> settings -> Functional_native.input ->
    (program, Problem.t list) result
  (** Consume mappings explicitly, validating their typed selection and native
      policies. Unsupported mappings must fail rather than being ignored. *)

  val serialize : ?control:Graded.Search_control.t -> ?on_event:(Functional_native.event -> unit) -> settings ->
    linker:Doc_ir.linker -> program -> (Native.candidate, Problem.t list) result
  (** A refused program's faults are its problems. A fault in the code of a
      source declaration is also reported to [on_event] as that
      declaration's failure, so that a partial export sets aside only the
      roots that reach it. *)

  val mapping_support : control:Graded.Search_control.t -> settings ->
    Mapping_entry.t -> (unit, Problem.t list) result
  (** Check provider support under these settings. Both direct lowering and
      dispatch check every selected entry under the same request control.
      Success grants no source, native execution or byte proof authority. *)
end
