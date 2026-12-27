[@@@warning "+4"]

exception Fault of {source : string; detail : string}

exception Stale of {source : string; detail : string}

let fault ~source fmt = Printf.ksprintf (fun detail -> raise (Fault {source; detail})) fmt

let stale ~source detail = raise (Stale {source; detail})

let message ~procedure ~source detail =
  if String.equal source procedure then procedure ^ ": " ^ detail
  else procedure ^ ": " ^ source ^ ": " ^ detail

let confine ~procedure action =
  try action () with
  | Fault {source; detail} -> Refusal.refuse_as Refusal.Fault (message ~procedure ~source detail)
  | Stale {source; detail} -> Refusal.refuse (message ~procedure ~source detail)
