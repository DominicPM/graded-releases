[@@@warning "+4"]

(** Hash tables keyed by theorems up to physical identity; see the
    interface. *)

include Hashtbl.Make (struct
  type t = Kernel.thm
  let equal = ( == )
  (* Re-presenting a theorem, lifting it to another grade or adding a
     hypothesis keeps its conclusion node, so the conclusion alone would put
     all of them in one bucket. *)
  let hash theorem =
    let hypothesis = match Kernel.hypotheses theorem with [] -> 0 | first :: _ -> Kernel.node_hash first in
    (Kernel.node_hash (Kernel.conclusion theorem) * 31 + Hashtbl.hash (Kernel.grade theorem)) * 31 + hypothesis
end)

let membership theorems =
  let table = create (List.length theorems) in
  List.iter (fun theorem -> replace table theorem ()) theorems;
  mem table
