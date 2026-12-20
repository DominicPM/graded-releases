[@@@warning "+4"]

(** Hash tables keyed by terms; see the interface. *)

include Hashtbl.Make (struct
  type t = Kernel.term
  let equal = Kernel.term_equal
  let hash = Kernel.term_hash
end)
