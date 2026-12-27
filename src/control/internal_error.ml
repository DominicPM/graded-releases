[@@@warning "+4"]

(** Faults of Graded itself; see the interface. *)

exception Violated of string

let violated fault = raise (Violated fault)

let head = function
  | first :: _ -> first
  | [] -> violated "the head of an empty list is taken"

let tail = function
  | _ :: rest -> rest
  | [] -> violated "the tail of an empty list is taken"

let nth list index =
  match if index < 0 then None else List.nth_opt list index with
  | Some element -> element
  | None -> violated ("element " ^ string_of_int index ^ " of a list of " ^ string_of_int (List.length list) ^ " is taken")

let expected what = function Some value -> value | None -> violated (what ^ " is absent")

let code = "internal.exception"

let describe = function
  | Violated fault -> "internal invariant violated: " ^ fault
  | Refusal.Refused {origin; reason} as exn ->
      (match origin with
       | Fault -> reason
       | Kernel_condition | Grade_exceeded | Not_applicable -> Printexc.to_string exn)
  | exn -> Printexc.to_string exn
