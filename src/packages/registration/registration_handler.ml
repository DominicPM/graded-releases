[@@@warning "+4"]

open Kernel

type role = { role : string; description : string; required : bool }

module type S = sig
  val name : string
  val roles : role list
  val accept : Environment.t -> scope:Namespace.t -> parameters:term list -> terms:(string * term) list ->
    facts:thm list -> Derivation_registry.bindings
end
