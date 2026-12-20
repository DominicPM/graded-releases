[@@@warning "+4"]

(** Hash tables keyed by theorems up to physical identity; see the
    interface. *)

include Hashtbl.Make (struct
  type t = Kernel.thm
  let equal = ( == )
  let hash theorem = Kernel.node_hash (Kernel.conclusion theorem)
end)

let membership theorems =
  let table = create (List.length theorems) in
  List.iter (fun theorem -> replace table theorem ()) theorems;
  mem table
