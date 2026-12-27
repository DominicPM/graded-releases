[@@@warning "+4"]

(** Where a range of a theory's earlier source now lies; see the interface. *)

(* Successors by earlier source, held weakly in it, so that a record goes
   with the last range into the source it is of. *)
module Successors = Ephemeron.K1.Make (struct
  type t = Source.t
  let equal = ( == )
  let hash = Source.identity
end)

let successors : Source.t Successors.t = Successors.create 64
let lock = Mutex.create ()

let succeed ~earlier ~later =
  if earlier != later then
    Mutex.protect lock (fun () ->
        if Successors.length successors >= 4096 then Successors.clean successors;
        Successors.replace successors earlier later)

let forward (range : Source.range) =
  match Mutex.protect lock (fun () -> Successors.find_opt successors range.source) with
  | None -> range
  | Some later ->
      match Theory_interface.source_anchors range.source, Theory_interface.source_anchors later with
      | Some earlier_anchors, Some later_anchors ->
          let anchor = Command_anchors.at earlier_anchors range.start in
          (match Command_anchors.find later_anchors anchor.key with
           | None -> range
           | Some moved ->
               let place at = Command_anchors.resolve moved (Command_anchors.position anchor at) in
               match Source.range later (place range.start) (place range.stop) with
               | forwarded -> forwarded
               | exception Invalid_argument _ -> range)
      | None, _ | _, None -> range
