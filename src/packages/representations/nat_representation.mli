(** Peano support and registry entries for bootstrapping datatype declarations. *)
module type S = Nat_representation_intf.S

module Make (_ : Environment.S) : S
