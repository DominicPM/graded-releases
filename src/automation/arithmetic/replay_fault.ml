[@@@warning "+4"]

exception Fault of {source : string; detail : string}

let fault ~source fmt = Printf.ksprintf (fun detail -> raise (Fault {source; detail})) fmt

let message ~procedure ~source detail =
  if String.equal source procedure then procedure ^ ": " ^ detail
  else procedure ^ ": " ^ source ^ ": " ^ detail

let refusal ~procedure = function
  | Fault {source; detail} -> Some (message ~procedure ~source detail)
  | _ -> None

let confine ~procedure action =
  try action () with
  | Fault {source; detail} -> Refusal.refuse (message ~procedure ~source detail)
