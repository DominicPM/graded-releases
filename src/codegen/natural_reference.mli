(** Checked constructor-driven finite value relations. These proof receipts do
    not certify execution of ordinary source helpers, their cost, a selected
    implementation, a mapped operation, native code or serialized bytes. *)
module Addition : sig
  type t
  val create : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
    Graded.Theory.t -> model:Graded.Native_natural_model.t -> (t, Problem.t list) result
  (** Reconstruct the finite addition rule from the supplied constructor-anchored
      model's declared evaluation law, a schema requiring that model, and the
      actual Church definition of its relation. A model without an evaluation
      law is refused. All evidence is bounded before specialisation; proof
      construction shares the request control. *)

  val validate : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
    Graded.Theory.t -> t -> (unit, Problem.t list) result
  (** Reconstruct and compare in the current signature and world. *)

  val model : t -> Graded.Native_natural_model.t
  val relation : t -> Graded.Kernel.term
  val definition : t -> Graded.Kernel.thm
  val schema : t -> Graded.Kernel.thm
  val rule : t -> Graded.Kernel.thm
  (** Closed generic theorem [ADD(a,b,A(a,b))] for this actual relation and model. *)

  val evidence : t -> Graded.Kernel.thm list
end
