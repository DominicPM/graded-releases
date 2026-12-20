(** Observational codata whose layer has a checked container presentation.
    Its names are checked by {!Codata.Package.define}, the only caller. *)
module Make (_ : Datatype.Package) (_ : Unit_representation.S) (_ : Tuple.S) : sig
  val define : Environment.t -> Codata_spec.t -> Codata_registry.t
end
