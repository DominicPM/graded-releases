[@@@warning "+4"]

(** Admission and drains of the shared theory pool under memory restraint;
    see the interface for the policy and its progress argument. *)

type phase = Open | Draining of { compactions : int; looks : int }

type readings = { restrained : bool; retaining : bool; rested : bool; requested : bool; compactions : int;
                  running : int; resuming : int; queued : int; computing : int; limit : int }

type action = Wait | Compact | Give_up

type decision = { phase : phase; admitting : int; action : action }

let patience = 40

let opened readings action = {phase = Open; admitting = (if readings.restrained then 1 else max 1 readings.limit); action}

let decide phase readings ~poll =
  (* Why a drain is wanted: a caller asked for a compaction that could not
     run, or restraint meets a footprint that only a compaction relieves. *)
  let cause = readings.requested || (readings.restrained && readings.retaining) in
  let drain compactions looks =
    let held looks action = {phase = Draining {compactions; looks}; admitting = 0; action} in
    if not poll || readings.running > 0 || readings.resuming > 0 then held looks Wait
    else if looks >= patience then opened readings Give_up
    else held (looks + 1) (if readings.computing = 0 then Compact else Wait) in
  match phase with
  | Open when readings.queued > 0 && cause && (readings.requested || readings.rested) -> drain readings.compactions 0
  | Open -> opened readings Wait
  | Draining {compactions; looks} ->
      if readings.queued = 0 || not cause || readings.compactions <> compactions then opened readings Wait
      else drain compactions looks
