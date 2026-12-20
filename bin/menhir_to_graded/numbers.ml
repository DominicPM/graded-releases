(* Positive binary numbers written as numerals. *)

let literal library k =
  if k < 1 then invalid_arg (Printf.sprintf "Numbers.literal: %d is not positive" k)
  else if k = 1 then Library.use library "one"
  else (
    ignore (Library.use library "numerals");
    string_of_int k)

let settled library k =
  if k < 1 then invalid_arg (Printf.sprintf "Numbers.settled: %d is not positive" k)
  else if k = 1 then Library.use library "one"
  else Library.use library (if k mod 2 = 0 then "bit0" else "bit1") ^ " " ^ literal library (k / 2)

let bundles library = if Library.used library "numerals" then [ Library.use library "numerals" ] else []
