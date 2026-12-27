[@@@warning "+4"]

(** The general typed backend contract. Source specializations feed the same
    checked program and native generator; support is not proof authority. *)
module type S = sig
  type settings
  type program
  val policy : Layout.policy
  val default_file : string
  val datatype_name : string list -> string
  val constructor_name : Graded.Kernel.term -> string
  val polymorphic_datatypes : settings -> bool
  val separate_type_namespace : settings -> bool
  val scoped_constructors : settings -> bool
  val named_codata_cells : settings -> bool
  val comment : string list -> string
  val documentation_destination : Layout.destination -> Doc_ir.destination
  val build : settings -> directory:string -> includes:string list -> edition:string option -> Native.artifact list ->
    (Native.command list, Problem.t list) result
  val runtime_directories : sdk:string -> string list
  val lower : ?control:Graded.Search_control.t -> ?on_event:(Functional_native.event -> unit) -> settings -> Functional_native.input -> (program, Problem.t list) result
  val serialize : ?control:Graded.Search_control.t -> ?on_event:(Functional_native.event -> unit) -> settings ->
    linker:Doc_ir.linker -> program -> (Native.candidate, Problem.t list) result
  val mapping_support : control:Graded.Search_control.t -> settings ->
    Mapping_entry.t -> (unit, Problem.t list) result
  (** Check provider support under these settings. Both direct lowering and
      dispatch check every selected entry under the same request control.
      Success grants no source, native execution or byte proof authority. *)
end
