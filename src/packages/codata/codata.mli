(** Observational codata, derived using finite paths and comprehension.
    The kernel is unchanged. Failed declarations restore every registration. *)
type t = Codata_registry.t
module type Package = sig
  val define : Environment.t -> Codata_spec.t -> t
  (** Derive the observational type and its observation, coinduction and
      corecursion interfaces. Direct observations use a finite-path
      representation; nested observations use certified container interfaces.
      This does not postulate a globally inhabited type: inhabitance is proved
      with the premises required by the representation, and a value
      observation whose type no search inhabits, as a concrete empty type,
      is a premise of it rather than a reason to refuse the declaration.
      A type, observation or corecursor [unfold_T] already declared, and
      parameters or observations named twice, are refused before anything
      is declared; the environment transaction restores registrations if
      declaration fails later. *)

  val register_container : Environment.t -> name:Ident.t -> Container_interface_spec.t -> facts:Kernel.thm list -> unit
  (** Certify existing public datatype operations before registering interface
      hints. The kernel is unchanged and existing public operations are retained. *)

  val corec : Environment.t -> Corec_spec.t -> Kernel.thm list
  (** {!Corec.define} over this package's datatypes, unit and tuples. *)
end
module Make (_ : Datatype.Package) (_ : Unit_representation.S) (_ : Tuple.S) : Package
