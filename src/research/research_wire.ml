(** The bridge protocol's lines; see the interface. *)
module J = Graded_wire.Json

let protocol = 1
type peer = { build : string; allow_build_mismatch : bool }

let handshake_bytes = 256 * 1024
let handshake_seconds = 10.

(* One bounded read within the handshake's time. [chunk] bytes are read at a
   time: one, so that a line consumes nothing after its newline, or a block
   until the peer closes. *)
let read_within fd ~limit ~chunk ~line =
  let buffer = Buffer.create 128 and block = Bytes.create chunk in
  let deadline = Deadline.after handshake_seconds in
  let rec next () =
    if Buffer.length buffer > limit || Deadline.expired deadline then None
    else match Unix.select [fd] [] [] (Deadline.remaining deadline) with
      | [], _, _ -> None
      | _ ->
          let count = Unix.read fd block 0 chunk in
          if count = 0 then (if line then None else Some (Buffer.contents buffer))
          else if line && Bytes.get block 0 = '\n' then Some (Buffer.contents buffer)
          else (Buffer.add_subbytes buffer block 0 count; next ())
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> next () in
  try next () with Unix.Unix_error _ -> None

let read_line fd = read_within fd ~limit:handshake_bytes ~chunk:1 ~line:true

let read_to_close fd =
  read_within fd ~limit:Graded_wire.Limits.agent.max_bytes ~chunk:65536 ~line:false
  |> Option.map String.trim

let write_all fd text = Mcp_transport.write_all fd text

let relay_all fd text = Mcp_transport.write_all ~seconds:infinity fd text

let send_line fd fields = write_all fd (J.encode (J.Object fields) ^ "\n")

let parse_line line =
  let {Graded_wire.Limits.max_bytes; max_depth; _} = Graded_wire.Limits.agent in
  try Some (J.parse ~max_bytes ~max_depth:(2 * max_depth) ~max_nodes:max_bytes line) with J.Error _ -> None

let[@warning "-4"] member name json = match json with J.Object _ -> J.member_opt name json | _ -> None

let line_members names line =
  let {Graded_wire.Limits.max_bytes; max_depth; _} = Graded_wire.Limits.agent in
  try J.members ~max_bytes ~max_depth:(2 * max_depth) ~max_nodes:max_bytes names line with J.Error _ -> []

let[@warning "-4"] text name json = match member name json with Some (J.String value) -> Some value | _ -> None

let[@warning "-4"] strings = function
  | Some (J.Array items) ->
      List.fold_right (fun item strings -> match item, strings with
          | J.String text, Some strings -> Some (text :: strings)
          | _ -> None) items (Some [])
  | _ -> None

let refusal ~build ~retry reason =
  ["graded", J.String "refused"; "protocol", J.integer protocol; "build", J.String build;
   "retry", J.Bool retry; "reason", J.String reason]
