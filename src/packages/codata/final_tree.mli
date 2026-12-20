(** Internal carrier construction for container-shaped final coalgebras.
    A source declaration must additionally prove its observations, corecursor
    and conditional inhabitance before publishing this carrier. *)
type t = private {
  paths : Datatype.t;
  root : Kernel.term;
  step : Kernel.term;
  subtype : Subtype.t;
  valid : Inductive.t;
  enabled : Kernel.term;
  root_shape : Kernel.term;
  root_shape_law : Kernel.thm;
  out : Kernel.term;
  out_law : Kernel.thm;
  coinduct : Kernel.thm;
  parameter_validity : Kernel.thm;
}
val shift : t -> Kernel.term -> Kernel.term -> Kernel.term
val condition : ?valid:Kernel.term -> t -> Kernel.term -> Kernel.term -> Kernel.term
module Make (_ : Datatype.Package) : sig
  val create : Environment.t -> name:Ident.t -> parameters:string list -> Container.t -> t
end
