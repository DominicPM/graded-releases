[@@@warning "+4"]

(** The names the definitional packages give the constants they generate:
    interface constants beside their declaration, construction constants in
    the reserved namespace beneath it. *)

let reserved = "internal"

let sibling ?(beside : Ident.t option) role name =
  Ident.sibling (Option.value beside ~default:name) (role ^ "_" ^ Ident.basename name)

let member role name = Ident.make (Ident.components name @ [ role ])

let internal role name = Ident.make (Ident.components name @ [ reserved; role ])

let is_internal name =
  let rec within = function
    | _ :: namespace :: _ :: _ when namespace = reserved -> true
    | _ :: rest -> within rest
    | [] -> false in
  within (String.split_on_char '.' name)
