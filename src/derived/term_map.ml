[@@@warning "+4"]

(** Maps keyed by terms up to alpha-equivalence; see the interface. *)

include Map.Make (struct type t = Kernel.term let compare = Kernel.alpha_compare end)
