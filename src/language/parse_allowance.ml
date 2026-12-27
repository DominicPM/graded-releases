[@@@warning "+4"]

type t = { items : int; mutable left : int }

let variable = "GRADED_PARSE_ITEMS"

let default_items = 1_100_000

let items_per_token = 256

(* An unusable setting is refused where it is first needed rather than
   raised while the program loads. *)
let configured = match Sys.getenv_opt variable with
  | None -> Ok default_items
  | Some text ->
      match int_of_string_opt (String.trim text) with
      | Some items when items >= 1 -> Ok items
      | Some _ | None -> Error (Printf.sprintf "%s must be a positive integer, not %S" variable text)

let setting = match configured with
  | Ok items -> string_of_int items
  | Error reason -> reason

let of_items items =
  if items < 1 then invalid_arg "Parse_allowance.of_items: no items";
  {items; left = items}

let for_tokens tokens = match configured with
  | Ok items -> of_items (max items (items_per_token * min Lexer.command_tokens tokens))
  | Error reason -> Refusal.refuse reason

let spend allowance =
  allowance.left > 0 && (
    allowance.left <- allowance.left - 1;
    true)

let exhausted allowance =
  Printf.sprintf "reading the input needs more than %d chart items, the most one parse may build; parenthesise what reads in \
                  several ways or divide the input, or set %s to a larger number" allowance.items variable
