[@@@warning "+4"]

(** The search steps, wall time and trace one research operation may spend;
    see the interface. *)
let default_steps = 1_000_000
let max_steps = 10_000_000
let default_seconds = 60
let max_seconds = 600
let max_job_seconds = 3600

type t = { steps : int; seconds : int; trace : bool }

module Schemas = Research_schemas

let steps = Schemas.bounded ~minimum:1 ~maximum:max_steps "maxSteps" ~description:(Printf.sprintf
    "Search steps for this operation's own proof search (default %d, at most %d); theories loaded from source have their own allowances"
    default_steps max_steps)

let seconds_description = Printf.sprintf
    "Wall-time limit for everything the operation does, loading theories and awaiting other loads' checks of them among it; a call's counts from its submission and includes waiting for capacity, and a job's, for a job submitted with graded_manage, counts from its admission, after it has waited its turn (default %d, at most %d; at most %d for a job)"
    default_seconds max_seconds max_job_seconds

(* A call's seconds are bounded by the time a client awaits it, a job's by
   the job limit; the schema states only the floor common to both. *)
let seconds ~job = Schemas.bounded ~minimum:1 ~maximum:(if job then max_job_seconds else max_seconds) "seconds"

let trace = Schemas.flag "trace" ~description:
    "Include bounded detailed proof-search events and a structured trace and profile of the automation (default false)"

let parse ?(job = false) params =
  {steps = Schemas.defaulted steps ~default:default_steps params;
   seconds = Schemas.defaulted (seconds ~job) ~default:default_seconds params;
   trace = Schemas.defaulted trace ~default:false params}

let properties =
  [Schemas.property steps;
   "seconds", Graded_wire.Json.Object ["type", Graded_wire.Json.String "integer"; "minimum", Graded_wire.Json.integer 1;
                                      "description", Graded_wire.Json.String seconds_description];
   Schemas.property trace]
