let natural text =
  try
    let value = Z.of_string text in
    if Z.sign value < 0 then None else Some value
  with Invalid_argument _ -> None

let combine operation a b =
  match natural a, natural b with
  | Some a, Some b -> Some (Z.to_string (operation a b))
  | _ -> None

let add = combine Z.add
let subtract = combine (fun a b -> Z.max Z.zero (Z.sub a b))

let power_of_two text =
  match natural text with
  | Some n when Z.compare n (Z.of_int 63) < 0 ->
      Some (Z.to_string (Z.shift_left Z.one (Z.to_int n)))
  | _ -> None

let nonnegative_int text =
  match natural text with
  | Some n when Z.fits_int n -> Some (Z.to_int n)
  | _ -> None
