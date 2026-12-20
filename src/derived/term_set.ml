[@@@warning "+4"]

(** Sets of terms up to alpha-equivalence; see the interface. *)

include Set.Make (struct type t = Kernel.term let compare = Kernel.alpha_compare end)
