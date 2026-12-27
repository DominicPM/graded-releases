[@@@warning "+4"]

(** Stable names of the named worlds; see the interface. *)

let name world = match World.coordinates world with
  | None -> "Ch"
  | Some (level, choice) ->
      let base = match level with
        | World.I -> "I" | Kp -> "Kp" | W -> "W" | D -> "D" | Sm -> "Sm" | C | C_bpi -> "C" in
      let choice = match choice with World.Plain -> "" | Cc -> "+Cc" | Dc -> "+Dc" in
      let bpi = match level with World.C_bpi -> "+BPI" | I | Kp | W | D | Sm | C -> "" in
      base ^ choice ^ bpi

let of_name spelling = List.find_opt (fun world -> String.equal (name world) spelling) World.all
