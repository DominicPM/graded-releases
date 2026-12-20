(** Checked quotient declarations visible to functional source planning.

    Quotient laws describe equivalence classes, not a chosen representative.
    Recognition confers no authority to execute a projection, comparison,
    lifted operation, or native representation. *)

type t = private {
  declaration : Graded.Quotient.t;
  ty : Graded.Kernel.simple_type;
  projection : Graded.Kernel.term;
  relation : Graded.Kernel.term;
  eq_iff : Graded.Kernel.thm;
  represented : Graded.Kernel.thm;
  cases : Graded.Kernel.thm;
  induct : Graded.Kernel.thm;
  lift : Graded.Kernel.thm;
}
(** One actual instantiation and the original checked package. *)

val find : Graded.Theory.t -> Graded.Kernel.simple_type -> t option
(** Find a visible declaration by the identity of its quotient type
    constructor, then instantiate every term and theorem at the requested
    actual type. A foreign, variable, or unrelated type returns [None]. *)

val validate : ?world:Graded.World.t -> Graded.Theory.t -> t -> (unit, Problem.t list) result
(** Verify that the original quotient is still visible and all instantiated
    laws are closed and admitted at the selected world. This establishes
    provenance only; native and operational obligations remain separate. *)

val projection : Graded.Theory.t -> Graded.Kernel.term -> t option
(** The quotient whose projection, at its actual instance, is exactly this
    constant term. Recognition is by the identity of the declaration's
    projection, never by name. *)
