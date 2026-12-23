[@@@warning "+4"]

(** Shrinking a tool result that is too large to send; see the interface. *)
module J = Graded_wire.Json

type bounds = { string_bytes : int; array_items : int }

let forms = [{string_bytes = 64 * 1024; array_items = 2000}; {string_bytes = 8 * 1024; array_items = 200};
             {string_bytes = 1024; array_items = 20}]

let rec take count = function
  | item :: rest when count > 0 -> item :: take (count - 1) rest
  | _ -> []

let shrink bounds value =
  let cuts = ref [] in
  let cut path what = cuts := J.String (Printf.sprintf "%s: %s" (String.concat "." (List.rev path)) what) :: !cuts in
  let rec go path = function
    | J.String text when String.length text > bounds.string_bytes ->
        let kept = Graded.Text.prefix ~bytes:bounds.string_bytes text in
        cut path (Printf.sprintf "%d of %d bytes omitted" (String.length text - String.length kept) (String.length text));
        J.String kept
    | J.Array items ->
        let count = List.length items in
        let items = if count > bounds.array_items then (
            cut path (Printf.sprintf "%d of %d items omitted" (count - bounds.array_items) count);
            take bounds.array_items items)
          else items in
        J.Array (List.mapi (fun index item -> go (Printf.sprintf "[%d]" index :: path) item) items)
    | J.Object fields -> J.Object (List.map (fun (name, item) -> name, go (name :: path) item) fields)
    | (J.Null | J.Bool _ | J.Number _ | J.String _) as scalar -> scalar in
  let shrunk = go [] value in
  shrunk, List.rev !cuts

let fit ~encodable value =
  if encodable value then Some value else
  match[@warning "-4"] value with
  | J.Object _ ->
      List.find_map (fun bounds ->
          match[@warning "-4"] shrink bounds value with
          | J.Object fields, (_ :: _ as cuts) ->
              let shrunk = J.Object (List.remove_assoc "truncated" fields @ ["truncated", J.Array cuts]) in
              if encodable shrunk then Some shrunk else None
          | _ -> None) forms
  | _ -> None
