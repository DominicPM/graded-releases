[@@@warning "+4"]

open Graded
open Theory_loader
module J = Graded_wire.Json

type verdict = Checked | Failed | Blocked_by of Theory_name.t

type row = {
  name : Theory_name.t;
  mutable timing : profile_timing option;
  mutable verdict : verdict option;
}

type t = {
  lock : Mutex.t;
  mutable size : int option;
  mutable rows : row array;
  mutable closed : bool;
}

let maximum_rows = 32_768
let create () = {lock = Mutex.create (); size = None; rows = [||]; closed = false}
(* Include up to five bounded headings and command timings per retained row. *)
let reservation _ = 48 * 1024 * 1024

let record profile = function
  | Profile_roster names ->
      let size = Array.length names in
      let rows = if size <= maximum_rows then
          Array.map (fun name -> {name; timing = None; verdict = None}) names
        else [||] in
      Mutex.protect profile.lock (fun () ->
          profile.rows <- rows;
          profile.size <- Some size;
          profile.closed <- false)
  | Profile_finished (index, timing) ->
      Mutex.protect profile.lock (fun () ->
          if index < Array.length profile.rows then profile.rows.(index).timing <- Some timing)
  | Profile_closed closure ->
      Mutex.protect profile.lock (fun () ->
          if Array.length profile.rows > 0 then
            List.iteri (fun index (_, status) ->
                let verdict = match status with
                  | Passed -> Checked
                  | Failed _ -> Failed
                  | Blocked prerequisite -> Blocked_by prerequisite in
                profile.rows.(index).verdict <- Some verdict) closure;
          profile.closed <- true)

let route = function
  | Setup -> "setup"
  | Memory_entry -> "memory"
  | Shared_result -> "shared"
  | Retained_failure -> "cachedFailure"
  | Whole_image -> "image"
  | Document -> "document"

let seconds elapsed = J.Number (Printf.sprintf "%.9f" elapsed)

let command_json (command : profile_command) =
  let outcome, source_checked = match command.outcome with
    | Theory_document.Command_checked {source_checked} -> "checked", J.Bool source_checked
    | Theory_document.Command_rejected -> "failed", J.Null
    | Theory_document.Command_interrupted -> "interrupted", J.Null in
  J.Object ["line", J.integer command.line; "heading", J.String command.heading;
            "seconds", seconds command.seconds; "outcome", J.String outcome; "sourceChecked", source_checked;
            "methods", J.Array (List.map (fun name -> J.String name) command.methods);
            "phaseSeconds", J.Object (List.map (fun (phase, elapsed) -> phase, seconds elapsed) command.phases);
            "phaseCounts", J.Object (List.map (fun (name, count) -> name, J.integer count) command.counts)]

let row_json ~running index (name, (timing : profile_timing option), verdict) =
  let status, blocked = match verdict, timing with
    | Some Checked, _ | None, Some {outcome = Completed; _} -> "checked", J.Null
    | Some Failed, _ | None, Some {outcome = Rejected_check; _} -> "failed", J.Null
    | Some (Blocked_by theory), _ -> "blocked", J.String (Theory_name.to_string theory)
    | None, Some {outcome = Interrupted_check; _} -> "interrupted", J.Null
    | None, None -> (if running then "pending" else "notMeasured"), J.Null in
  let timing = match timing with
    | None -> J.Null
    | Some data -> J.Object [
        "route", J.String (route data.route);
        "warmLookupSeconds", seconds data.lookup_seconds;
        "coordinatorWaitSeconds", seconds data.coordinator_wait_seconds;
        "prepareSeconds", seconds data.prepare_seconds;
        "workerWaitSeconds", seconds data.worker_wait_seconds;
        "workSeconds", seconds data.work_seconds;
        "sharedWaitSeconds", seconds data.shared_wait_seconds;
        "imageReadSeconds", seconds data.image_read_seconds;
        "documentSeconds", seconds data.document_seconds;
        "imageRecordSeconds", seconds data.image_record_seconds;
        "documentSteps", J.integer data.document_steps;
        "documentUnchargedSteps", J.integer data.document_uncharged_steps;
        "slowestCommand", Option.fold ~none:J.Null ~some:command_json data.slowest_command;
        "slowCommands", J.Array (List.map command_json data.slow_commands)] in
  J.Object ["index", J.integer index; "theory", J.String (Theory_name.to_string name);
            "status", J.String status; "blockedBy", blocked; "timing", timing]

let page profile ~running ~offset ~limit =
  let size, closed, retained, rows = Mutex.protect profile.lock (fun () ->
      let retained = Array.length profile.rows in
      let count = Int.min limit (Int.max 0 (retained - offset)) in
      let rows = List.init count (fun local ->
          let row = profile.rows.(offset + local) in
          row.name, row.timing, row.verdict) in
      profile.size, profile.closed, retained, rows) in
  let next = if offset + List.length rows < retained then J.integer (offset + List.length rows) else J.Null in
  J.Object [
    "theories", Option.fold ~none:J.Null ~some:J.integer size;
    "closureComplete", J.Bool closed;
    "retainedTheories", J.integer retained;
    "retentionLimit", J.integer maximum_rows;
    "nextOffset", next;
    "rows", J.Array (List.mapi (fun local -> row_json ~running (offset + local)) rows)]
