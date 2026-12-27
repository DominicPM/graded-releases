[@@@warning "+4"]

(** The server's load as a tool result reports it; see the interface. *)
module J = Graded_wire.Json

type pressure = Low | Moderate | High | Saturated

type t = {
  operations : Research_scheduler.load;
  theories : Graded.Theory_scheduler.usage;
}

(* A wait for a place as long as a call's default limit means such a call
   would be refused, or spend its limit queued: the server is saturated for
   a client that does not plan for it. *)
let saturated_wait = float_of_int Research_budget.default_seconds

let theories_waiting {theories; _} = theories.queued > 0 && theories.running + theories.assisting >= theories.limit

(* Checks queued while memory is pressured wait for the running check to
   end: the pool starts none beside it. *)
let memory_held {theories; _} =
  theories.queued > 0 && theories.admitting < theories.limit
  && theories.running + theories.assisting >= theories.admitting

(* Checks queued while cores are free wait for a worker, not a core: every
   worker the pool may spawn is taken, each running or holding a check that
   waits without a core, for another load's check or for its image to be
   written. Workers spawned stay for the process's life, so their number
   alone says nothing: an idle one would take the work. *)
let workers_taken {theories; _} =
  theories.queued > 0 && theories.running + theories.assisting < theories.admitting
  && theories.blocked > 0 && theories.workers >= Graded.Domain_budget.theory_workers
  && theories.running + theories.assisting + theories.blocked + theories.resuming >= theories.workers

(* The domains busy now, all contending for the cores: the operations
   running, whose own proof search runs on their domains, the abandoned ones
   still running, and the theory workers checking or discovering theories. *)
let busy {operations; theories; _} = operations.active + operations.abandoned + theories.running + theories.assisting

(* Whether so many abandoned operations still run that bounded operations
   are refused. *)
let refusing {operations; _} = operations.abandoned >= Graded.Domain_budget.abandoned

(* The host's memory, whether or not a budget was asked for: a footprint
   near exhausting the host, live data implying one, or a host short of
   available memory is high pressure; a footprint of nearly half the host
   is reason to release what is unused. *)
let host_dangerous () =
  Graded.Runtime_memory.footprint_dangerous () || Graded.Runtime_memory.live_dangerous ()
  || Graded.Runtime_memory.host_short ()
let host_pressured () = Graded.Runtime_memory.footprint_pressured ()

let pressure ({operations; theories; _} as load) =
  let busy = busy load in
  if Graded.Runtime_memory.confirmed_pressure () then Saturated
  else if refusing load || busy >= 2 * theories.limit
     || (operations.queued > 0
         && (operations.estimated_wait >= saturated_wait || operations.queued >= operations.capacity)) then Saturated
  else if operations.queued > 0 || operations.active + operations.abandoned >= operations.capacity
          || theories_waiting load || memory_held load || workers_taken load || busy >= theories.limit
          || host_dangerous () then High
  else if 2 * busy >= theories.limit || operations.waits <> [] || operations.abandoned > 0 || host_pressured () then
    Moderate
  else Low

let plural count singular plural_form = Printf.sprintf "%d %s" count (if count = 1 then singular else plural_form)

(* The distinct things waited for, the most awaited first, with how many
   operations wait for each. *)
let awaited waits =
  let counts = List.fold_left (fun counts wait ->
      let count = Option.value ~default:0 (List.assoc_opt wait counts) in
      (wait, count + 1) :: List.remove_assoc wait counts) [] waits in
  List.stable_sort (fun (_, a) (_, b) -> Int.compare b a) (List.rev counts)

let advice ({operations; theories; _} as load) =
  if pressure load = Low then []
  else
    let unavailable =
      if refusing load then
        [Printf.sprintf "%s, ignoring cancellation, the most the server tolerates: new operations are refused \
                         until they end, so wait rather than retry."
           (plural operations.abandoned "abandoned operation still runs" "abandoned operations still run")]
      else [] in
    let queued =
      if operations.queued > 0 then
        [Printf.sprintf "%s for the %d operation places, %d of them this connection's: send fewer calls at once, \
                         batch related edits into one graded_commit, and reuse open contexts and branches rather than \
                         opening new ones."
           (plural operations.queued "operation waits" "operations wait") operations.capacity operations.own_queued]
      else [] in
    let wait =
      if operations.estimated_wait >= 1. then
        [Printf.sprintf "A new operation would wait about %.0f s for a place: give it seconds beyond that, or submit it \
                         with graded_manage submit and poll it, rather than retrying at once."
           operations.estimated_wait]
      else [] in
    let share =
      if operations.share < operations.capacity && operations.own_running + operations.own_abandoned >= operations.share then
        [Printf.sprintf "This connection runs its share of %d operations while other connections are attached: its \
                         further calls wait for its own to end, so poll or cancel those first."
           operations.share]
      else [] in
    let cores =
      if theories_waiting load then
        [Printf.sprintf "All %d cores are %s theories and %s: avoid preparing edits to theories low in \
                         the import graph, whose importers must all be rechecked, until the queue drains."
           theories.limit (if theories.assisting > 0 then "checking or discovering" else "checking")
           (plural theories.queued "more check waits" "more checks wait")]
      else [] in
    let memory =
      if memory_held load && theories.draining then
        let under_way = theories.running + theories.assisting in
        let until = if under_way = 0 then "no request is computing"
          else Printf.sprintf "the %s" (plural under_way "check under way finishes" "checks under way finish") in
        [Printf.sprintf "%s while the server drains to compact its heap, the longest for %d s: its footprint retains \
                         the free space of a passed peak, so no check starts until %s and the heap is compacted, which \
                         stops the server for a few seconds per GiB. This is not a stall: wait rather than repeat calls."
           (plural theories.queued "check waits" "checks wait") (int_of_float (Float.ceil theories.oldest_queued_seconds))
           until]
      else if memory_held load then
        (* The pressure is read again, and may have receded since. *)
        let reason = match Graded.Runtime_memory.restraint () with
          | Some restraint -> " (" ^ Graded.Runtime_memory.describe_restraint restraint ^ ")"
          | None -> "" in
        [Printf.sprintf "%s while memory is pressured%s, the longest for %d s: no check starts beside a running one \
                         until it recedes, so release unused handles and do not repeat calls that need theories checked."
           (plural theories.queued "check waits" "checks wait") reason
           (int_of_float (Float.ceil theories.oldest_queued_seconds))]
      else [] in
    let workers =
      if workers_taken load then
        [Printf.sprintf "%s for a theory worker although only %d of the %d cores are checking: all %d workers \
                         are taken, %d by checks waiting for other checks or for their images to be written, \
                         so new checks wait for those to end; do not repeat calls that need theories checked."
           (plural theories.queued "check waits" "checks wait") (theories.running + theories.assisting) theories.limit
           theories.workers (theories.blocked + theories.resuming)]
      else [] in
    let waits = match awaited operations.waits with
      | [] -> []
      | (wait, count) :: others ->
          [Printf.sprintf "%s waiting for %s%s: a call that needs the same theories waits for that too, so do not \
                           repeat it."
             (plural count "operation is" "operations are") wait
             (if others = [] then "" else Printf.sprintf ", and %d for other checks"
                                            (List.fold_left (fun total (_, count) -> total + count) 0 others))]
    in
    let runaways =
      if operations.abandoned > 0 && not (refusing load) then
        [Printf.sprintf "%s after ignoring cancellation, each holding an operation place and a core until it \
                         ends%s: use smaller seconds or maxSteps."
           (plural operations.abandoned "abandoned operation still runs" "abandoned operations still run")
           (if operations.own_abandoned > 0 then
              Printf.sprintf ", %d of them this connection's, counting against its share" operations.own_abandoned
            else "")]
      else [] in
    let busy =
      let busy = busy load in
      if 2 * busy >= theories.limit && operations.queued = 0
         && not (theories_waiting load || memory_held load || workers_taken load) then
        let discovering =
          if theories.assisting > 0 then Printf.sprintf ", %d workers discovering theories" theories.assisting else "" in
        [Printf.sprintf "%d domains are busy for %d cores (%d operations running, %d abandoned, %d theories \
                         checking%s): prefer experiments in open contexts, existing handles and batched edits to new \
                         prepares, contexts and many small calls."
           busy theories.limit operations.active operations.abandoned theories.running discovering]
      else [] in
    let host =
      let usage = Graded.Runtime_memory.usage () in
      match usage.footprint_bytes, usage.physical_bytes with
      | Some footprint, Some physical when host_pressured () ->
          [Printf.sprintf "The server's footprint is %d%% of the host's memory%s: release unused handles and \
                           contexts, and open no more than the work needs until it recedes."
             (int_of_float (Float.round (100. *. float_of_int footprint /. float_of_int physical)))
             (if Graded.Runtime_memory.footprint_dangerous () then ", near exhausting it" else "")]
      | _ -> [] in
    (if Graded.Runtime_memory.confirmed_pressure () then
       ["The server is near its configured memory budget: release unused handles and let active work finish before submitting more."]
     else []) @ host @ unavailable @ queued @ wait @ share @ cores @ memory @ workers @ waits @ runaways @ busy

let pressure_name = function Low -> "low" | Moderate -> "moderate" | High -> "high" | Saturated -> "saturated"

let to_json ({operations; theories; _} as load) =
  J.Object ([
      "pressure", J.String (pressure_name (pressure load));
      "activeOperations", J.integer operations.active; "operationCapacity", J.integer operations.capacity;
      "queuedOperations", J.integer operations.queued; "connectionCapacity", J.integer operations.share;
      "theoriesChecking", J.integer theories.running; "theoriesDiscovering", J.integer theories.assisting;
      "theoriesQueued", J.integer theories.queued; "theoriesDraining", J.Bool theories.draining;
      "oldestQueuedSeconds", J.integer (int_of_float (Float.ceil theories.oldest_queued_seconds));
      "cores", J.integer theories.limit; "waitingOperations", J.integer (List.length operations.waits);
      "abandonedOperations", J.integer operations.abandoned; "busyDomains", J.integer (busy load);
      "estimatedWaitSeconds", J.integer (int_of_float (Float.ceil operations.estimated_wait))]
    @ match advice load with [] -> [] | advice -> ["advice", J.Array (List.map (fun text -> J.String text) advice)])

let output_schema =
  let typed kind = J.Object ["type", J.String kind] in
  "load", J.Object ["type", J.String "object"; "properties", J.Object (
      ["pressure", J.Object ["type", J.String "string";
                             "enum", J.Array (List.map (fun name -> J.String name) ["low"; "moderate"; "high"; "saturated"])]]
      @ List.map (fun name -> name, typed "integer")
        ["activeOperations"; "operationCapacity"; "queuedOperations"; "connectionCapacity"; "theoriesChecking";
         "theoriesDiscovering"; "theoriesQueued"; "oldestQueuedSeconds"; "cores"; "waitingOperations"; "abandonedOperations"; "busyDomains"; "estimatedWaitSeconds"]
      @ ["theoriesDraining", typed "boolean"; "advice", J.Object ["type", J.String "array"; "items", typed "string"]])]
