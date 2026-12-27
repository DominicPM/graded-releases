(** The theory pool's admission under memory restraint never stalls: queued
    work starts, or the heap is compacted, within a bounded number of
    looks, over every reading and generated sequence of readings. *)
open Graded
open Check

module P = Admission_policy

let readings ?(restrained = true) ?(retaining = true) ?(rested = true) ?(requested = false) ?(compactions = 0)
    ?(running = 0) ?(resuming = 0) ?(queued = 3) ?(computing = 0) ?(limit = 4) () =
  {P.restrained; retaining; rested; requested; compactions; running; resuming; queued; computing; limit}

let draining = function P.Draining _ -> true | Open -> false
let looks = function P.Draining {looks; _} -> looks | Open -> 0

(* The invariants every single decision keeps, whatever its inputs. *)
let single phase (r : P.readings) ~poll =
  let decision = P.decide phase r ~poll in
  let opened = not (draining decision.phase) in
  (not opened || decision.admitting >= 1)
  && (opened || (decision.admitting = 0 && r.queued > 0))
  && (poll || decision.action = P.Wait)
  && (poll || not (draining phase && draining decision.phase) || looks phase = looks decision.phase)
  (* Neither a footprint that is mostly live data nor one under its rest
     drains the pool without a request. *)
  && (r.requested || r.retaining || opened)
  && (r.requested || r.rested || draining phase || opened)
  && (decision.action <> P.Compact || r.computing = 0)

let () =
  run "the policy's decisions" (fun () ->
      let decide ?(poll = true) phase r = P.decide phase r ~poll in
      let free = decide P.Open (readings ~restrained:false ()) in
      check "without restraint the pool runs a task per core" (free.phase = Open && free.admitting = 4 && free.action = Wait);
      let live = decide P.Open (readings ~retaining:false ()) in
      check "restraint by live data admits one task at a time and drains nothing" (live.phase = Open && live.admitting = 1);
      let resting = decide P.Open (readings ~rested:false ()) in
      check "a retaining footprint within the rest of a compaction admits one at a time" (resting.admitting = 1);
      let idle = decide P.Open (readings ~queued:0 ()) in
      check "nothing queued drains nothing" (idle.phase = Open);
      let held = decide ~poll:false P.Open (readings ~running:1 ()) in
      check "restraint meeting a retaining footprint drains, admitting nothing"
        (draining held.phase && held.admitting = 0 && held.action = Wait);
      let still = decide held.phase (readings ~running:1 ()) in
      check "looks while a task is under way wait for it, and count towards no patience"
        (draining still.phase && looks still.phase = 0 && still.action = Wait);
      let resumed = decide held.phase (readings ~resuming:1 ()) in
      check "a task resuming is under way too" (looks resumed.phase = 0 && resumed.action = Wait);
      let drained = decide still.phase (readings ()) in
      check "once nothing is under way and nothing computes, the pool compacts" (drained.action = Compact);
      let after = decide drained.phase (readings ~rested:false ~compactions:1 ()) in
      check "a compaction since the drain began ends it, and admits again"
        (after.phase = Open && after.admitting = 1 && after.action = Wait);
      let receded = decide held.phase (readings ~restrained:false ()) in
      check "restraint receding ends the drain" (receded.phase = Open && receded.admitting = 4);
      let requested = decide P.Open (readings ~restrained:false ~retaining:false ~rested:false ~requested:true ()) in
      check "a request drains whatever the restraint and the rest" (draining requested.phase && requested.action = Compact);
      let rec busy phase count =
        let decision = decide phase (readings ~computing:1 ()) in
        if decision.action = P.Wait && draining decision.phase && count <= P.patience then busy decision.phase (count + 1)
        else decision, count in
      let given_up, waited = busy held.phase 0 in
      check "a domain computing throughout the patience gives the drain up, admitting one task again"
        (waited = P.patience && given_up.action = Give_up && given_up.phase = Open && given_up.admitting = 1));

  run "every decision keeps the invariants, exhaustively over small readings" (fun () ->
      let bools = [false; true] in
      let phases = P.Open :: List.concat_map (fun compactions ->
          List.map (fun looks -> P.Draining {compactions; looks}) [0; 1; P.patience - 1; P.patience]) [0; 1] in
      let failures = ref 0 and cases = ref 0 in
      List.iter (fun phase -> List.iter (fun restrained -> List.iter (fun retaining -> List.iter (fun rested ->
          List.iter (fun requested -> List.iter (fun compactions -> List.iter (fun running -> List.iter (fun resuming ->
              List.iter (fun queued -> List.iter (fun computing -> List.iter (fun limit -> List.iter (fun poll ->
                  incr cases;
                  let r = readings ~restrained ~retaining ~rested ~requested ~compactions ~running ~resuming ~queued
                      ~computing ~limit () in
                  if not (single phase r ~poll) then incr failures)
                  bools) [1; 4]) [0; 1]) [0; 1; 2]) [0; 1]) [0; 1; 2]) [0; 1]) bools) bools) bools) bools)
        phases;
      check (Printf.sprintf "all %d cases keep them (%d failed)" !cases !failures) (!failures = 0));

  run "no generated sequence of readings stalls queued work" (fun () ->
      (* A fixed seed: the sequences are the same on every run. *)
      let random = Random.State.make [|20261226|] in
      let pick list = List.nth list (Random.State.int random (List.length list)) in
      let chance percent = Random.State.int random 100 < percent in
      let violations = ref 0 and longest = ref 0 and compactions_seen = ref 0 and give_ups = ref 0 in
      for _ = 1 to 4000 do
        (* Each sequence has its own temper: some are pressed throughout,
           some have a domain computing throughout, so that long drains,
           compactions and drains given up all occur. *)
        let pressed = chance 50 and busy = chance 30 in
        let phase = ref P.Open and compactions = ref 0 and rested = ref true and requested = ref false in
        let running = ref (pick [0; 1; 2]) and resuming = ref (pick [0; 0; 1]) in
        (* Looks in a row with work queued and nothing under way, in which
           no task could start and no compaction ran. *)
        let stalled = ref 0 in
        for _ = 1 to 300 do
          let poll = chance 70 in
          let queued = if chance 2 then 0 else pick [1; 3; 12] in
          let r = readings ~restrained:(pressed || chance 60) ~retaining:(pressed || chance 60)
              ~rested:!rested ~requested:!requested ~compactions:!compactions ~running:!running ~resuming:!resuming ~queued
              ~computing:(if busy then pick [1; 3] else pick [0; 0; 1]) ~limit:(pick [1; 2; 8]) () in
          let decision = P.decide !phase r ~poll in
          if not (single !phase r ~poll) then incr violations;
          let compacted = decision.action = P.Compact && chance 60 in
          if compacted then (incr compactions; incr compactions_seen; rested := false; requested := false);
          if decision.action = P.Give_up then (incr give_ups; rested := false; requested := false);
          let progress = compacted || decision.admitting > r.running + r.resuming in
          if poll && queued > 0 && r.running = 0 && r.resuming = 0 then
            (if progress then stalled := 0 else incr stalled)
          else if progress || r.running > 0 || r.resuming > 0 || queued = 0 then stalled := 0;
          longest := max !longest !stalled;
          if !stalled > P.patience + 1 then incr violations;
          phase := decision.phase;
          (* The world moves on: a rest passes, a caller asks, and tasks
             under way finish; while nothing is admitted, none starts. *)
          if chance 3 then rested := true;
          if chance 2 then requested := true;
          if decision.admitting = 0 then (
            running := Random.State.int random (!running + 1);
            resuming := Random.State.int random (!resuming + 1))
          else (running := pick [0; 0; 1; 2]; resuming := pick [0; 0; 0; 1])
        done
      done;
      check "the generated sequences compact and give drains up" (!compactions_seen > 0 && !give_ups > 0);
      check (Printf.sprintf "no look stalls beyond the patience (longest %d, %d violations)" !longest !violations)
        (!violations = 0 && !longest <= P.patience + 1))
