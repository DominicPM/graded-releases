(** Minimal conservative representation used by datatype construction.
    Its constants are named in the prelude theory [Prelude.Unit], which documents
    them and adds their notation; further operations and laws live in the
    source library. This module introduces no user axiom. *)
module type S = Unit_representation_intf.S

module Make (_ : Environment.S) : S
