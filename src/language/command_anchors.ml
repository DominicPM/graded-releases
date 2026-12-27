[@@@warning "+4"]

(** Positions of a theory's source named by the commands they lie in; see the
    interface. *)

type anchor = { key : string; start : int; body : int; stop : int }

type t = { starts : int array; anchors : anchor array; header : anchor; keyed : (string, anchor) Hashtbl.t }

let header_key = "header"

let make ~length commands =
  let anchors = Array.of_list (List.stable_sort (fun a b -> Int.compare a.start b.start) commands) in
  let first = if Array.length anchors = 0 then length else anchors.(0).start in
  let header = {key = header_key; start = 0; body = first; stop = first} in
  let keyed = Hashtbl.create (Array.length anchors + 1) in
  Hashtbl.replace keyed header_key header;
  Array.iter (fun anchor ->
      if Hashtbl.mem keyed anchor.key then invalid_arg ("Command_anchors.make: two commands keyed " ^ anchor.key);
      if anchor.start > anchor.body || anchor.body > anchor.stop then invalid_arg "Command_anchors.make: a command out of order";
      Hashtbl.replace keyed anchor.key anchor) anchors;
  {starts = Array.map (fun anchor -> anchor.start) anchors; anchors; header; keyed}

let at anchors offset =
  (* The last command whose extent starts at or before the offset. *)
  let rec search low high =
    if low >= high then low - 1
    else
      let middle = low + (high - low) / 2 in
      if anchors.starts.(middle) <= offset then search (middle + 1) high else search low middle in
  let index = search 0 (Array.length anchors.starts) in
  if index >= 0 then anchors.anchors.(index) else anchors.header

let find anchors key = Hashtbl.find_opt anchors.keyed key

type position = From_start of int | Before_stop of int | After_stop of int

let position anchor at =
  if at < anchor.start then invalid_arg "Command_anchors.position: a position before its anchor";
  if at < anchor.body then From_start (at - anchor.start)
  else if at <= anchor.stop then Before_stop (anchor.stop - at)
  else After_stop (at - anchor.stop)

let code = function
  | From_start distance -> 0, distance
  | Before_stop distance -> 1, distance
  | After_stop distance -> 2, distance

let of_code (tag, distance) =
  if distance < 0 then None
  else match tag with
    | 0 -> Some (From_start distance)
    | 1 -> Some (Before_stop distance)
    | 2 -> Some (After_stop distance)
    | _ -> None

let resolve anchor = function
  | From_start distance -> anchor.start + distance
  | Before_stop distance -> anchor.stop - distance
  | After_stop distance -> anchor.stop + distance
