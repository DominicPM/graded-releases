(** Minimal conservative representation used by datatype construction.
    Its constants are named in the prelude theory [Prelude.Product], which documents
    them and adds their notation; further operations and laws live in the
    source library. This module introduces no user axiom. *)
module type S = Product_representation_intf.S

module Make (_ : Environment.S) : S
