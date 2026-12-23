(** Per-invocation search budgets, cancellation and trace delivery.  Atomic
    counters belong to one request; worker callbacks are explicitly replaced. *)

[@@@warning "+4"]

type event = { engine : string; message : string }

type config = {
  max_steps : int;
  cancelled : unit -> bool;
  trace : (event -> unit) option;
}

let default = {max_steps = 1_000_000; cancelled = (fun () -> false); trace = None}

(* [origin] is the generation of the {!start} that made [remaining]; worker
   views share both. *)
type t = { config : config; every_step : bool; remaining : int Atomic.t; ticks : int Atomic.t; details : bool Atomic.t;
           stopped : string option Atomic.t; generation : int; origin : int }

(* Read by every request that polls, written by every one that starts. *)
let generations = Atomic.make_contended 0

(* Saved justifications may capture an earlier invocation's control. Their
   later reconstruction belongs to the new request, without mutating any
   captured control shared by sibling branches. *)
let reconstruction = Domain.DLS.new_key (fun () -> None)
let current control = match Domain.DLS.get reconstruction with
  | Some (request, cutoff) when control.generation <= cutoff -> request
  | _ -> control

(* These domain-local scopes must restore their roots even during allocation
   failure. Preallocate their state and callbacks before installation, and
   restore before copying an exception backtrace (which Fun.protect does
   before its finalizer). *)
let[@inline never] protect_scope ~finally action =
  match action () with
  | value -> finally (); value
  | exception error -> finally (); raise error

let reconstruct control action =
  let previous = Domain.DLS.get reconstruction in
  let request = match previous with Some (request, _) -> request | None -> control in
  let next = Some (request, Atomic.get generations) in
  let finally () = Domain.DLS.set reconstruction previous in
  protect_scope ~finally (fun () ->
      Domain.DLS.set reconstruction next;
      action ())

exception Cancelled = Control_exception.Cancelled

exception Resource_limit = Control_exception.Resource_limit

let exceeded = Control_exception.exceeded

let steps_exhausted () = exceeded ~cause:Control_exception.Steps "search step budget exhausted"

let memory_reached exhaustion =
  exceeded ~cause:Control_exception.Memory
    ("the memory budget was reached: " ^ Runtime_memory.describe_exhaustion exhaustion)

let () = Proof_trace.classify (function
    | Cancelled -> Some Proof_trace.Cancelled
    | Resource_limit {message; _} -> Some (Proof_trace.Exhausted message)
    | Work_budget.Exhausted -> Some (Proof_trace.Exhausted "kernel work budget exhausted")
    | _ -> None)

let start config =
  if config.max_steps < 1 then invalid_arg "search step budget must be positive";
  if config.cancelled () then raise Cancelled;
  let generation = Atomic.fetch_and_add generations 1 + 1 in
  {config; every_step = false; remaining = Atomic.make config.max_steps; ticks = Atomic.make 0; details = Atomic.make true;
   stopped = Atomic.make None; generation; origin = generation}

let explain_stop control notes =
  ignore (Atomic.compare_and_set (current control).stopped None (Some notes))

let stop_explanation control = Atomic.get control.stopped

(* A cancellation callback may inspect a proof trace, whose kernel work can
   itself reach an observation scope. Do not recursively invoke the same
   callback, but continue to poll any different control it uses. *)
let polling = Domain.DLS.new_key (fun () -> [])

let poll control =
  let control = current control in
  let active = Domain.DLS.get polling in
  if not (List.exists (fun other -> other == control) active) then begin
    let next = control :: active in
    let finally () = Domain.DLS.set polling active in
    protect_scope ~finally (fun () ->
        Domain.DLS.set polling next;
        if control.config.cancelled () then raise Cancelled;
        match Runtime_memory.exhaustion () with
        | Some exhaustion -> memory_reached exhaustion
        | None -> ())
  end

(* Polling reads the clock and may gather every domain's collector counters,
   while search steps and nested resolutions are far more frequent than any
   caller needs to notice cancellation or memory pressure. They poll on the
   first of every [observed_charges] calls on a control, so that lag is
   bounded by a fixed number of steps. Scopes and checkpoints call [poll]
   directly. *)
let observed_charges = 64

let tick control =
  if control.every_step || Atomic.fetch_and_add control.ticks 1 land (observed_charges - 1) = 0 then poll control

let resolve ?(config = default) = function
  | None -> start config
  | Some control -> let control = current control in tick control; control

let maximum_steps control = (current control).config.max_steps

(* Work that charges no search step, such as the kernel's, the printer's and
   the reader's, charges the work budget instead; the scope opened here polls
   the control every [observed_charges] of those charges, which keeps the
   cost of reading the clock small beside the work. *)
let with_batched_poll ~poll action =
  let charges = ref 0 in
  let charged () =
    incr charges;
    if !charges >= observed_charges then (charges := 0; poll ()) in
  poll ();
  let result = action charged in
  poll ();
  result

let observe control action =
  let observed () = if not (Proof_trace.in_cancellation_snapshot ()) then poll control in
  Work_budget.with_limit ~steps:max_int ~poll_every:observed_charges ~observe:observed ~poll:observed action

(* A work scope drawing on the local count [remaining], which the caller
   may read once the scope ends. The allowance is the trusted scope's own,
   which polls on every [observed_charges]-th charge and on the charge that
   would exceed the allowance, and calls nothing between them. Counting
   those polls tells the last one: on it the scope polls the control even
   within a cancellation snapshot and raises [exhausted] before the trusted
   scope would raise its own exhaustion. The trusted allowance stays the
   backstop: a miscount here can only end the scope early, never let it run
   past the allowance. Uncharged work is observed at the same cadence within
   each section, and again as the section returns. *)
let work_limit remaining ~exhausted control action =
  poll control;
  if !remaining < 1 then invalid_arg "work budget must be positive";
  let allowance = !remaining in
  let cadence = allowance / observed_charges in
  let polls = ref 0 in
  let observed () = if not (Proof_trace.in_cancellation_snapshot ()) then poll control in
  let charge () =
    incr polls;
    if !polls > cadence then begin
      remaining := 0;
      poll control;
      raise (exhausted ())
    end;
    observed () in
  let result, spent = Work_budget.measured (fun () ->
      Work_budget.with_limit ~steps:allowance ~poll_every:observed_charges
        ~observe:observed ~leave:observed ~poll:charge (fun () ->
          let result = action control in
          poll control;
          result)) in
  remaining := allowance - spent;
  result

let with_work_limit ~steps ~exhausted control action = work_limit (ref steps) ~exhausted control action

(* Within {!detached}, a count of its own and the last generation it
   covers: a charge to a counter started before the scope draws on that
   count instead. Polling, tracing and cancellation are unchanged. *)
let detachment : (int Atomic.t * int) option Domain.DLS.key = Domain.DLS.new_key (fun () -> None)

let counter control = match Domain.DLS.get detachment with
  | Some (count, cutoff) when control.origin <= cutoff -> count
  | _ -> control.remaining

(* The count whose exhaustion this domain last raised, when it was a
   detached scope's: a scope ends without a result only when its own count
   ran out, not when a request started within it ran out while the scope's
   count happened to stand at zero. *)
let exhausted_count : int Atomic.t option Domain.DLS.key = Domain.DLS.new_key (fun () -> None)

(* Within {!limited}, the allowances still to be spent, innermost first, each
   with the last generation it covers. They are charged beside the request's
   count, not in place of it. *)
let allowances : (int ref * int) list Domain.DLS.key = Domain.DLS.new_key (fun () -> [])

(* The allowance whose exhaustion this domain last raised, so that the scope
   it belongs to, and no other, ends without a result. *)
let exhausted_allowance : int ref option Domain.DLS.key = Domain.DLS.new_key (fun () -> None)

(* A charge of [steps] polls if any of as many ticks would have, and takes
   what remains of the budget before refusing the rest. *)
let charge control steps =
  if steps < 0 then invalid_arg "a search step charge must not be negative";
  if steps > 0 then begin
    let control = current control in
    let offset = Atomic.fetch_and_add control.ticks steps land (observed_charges - 1) in
    if control.every_step || offset = 0 || offset + steps > observed_charges then poll control;
    let counter = counter control in
    let exhausted () =
      Domain.DLS.set exhausted_count (if counter == control.remaining then None else Some counter);
      Domain.DLS.set exhausted_allowance None;
      steps_exhausted () in
    let rec take () =
      let remaining = Atomic.get counter in
      if remaining = 0 then exhausted ();
      let taken = min steps remaining in
      if Atomic.compare_and_set counter remaining (remaining - taken) then taken else take () in
    let taken = take () in
    Proof_trace.steps taken;
    if taken < steps then exhausted ();
    List.iter (fun (allowance, cutoff) ->
        if control.origin <= cutoff then begin
          allowance := !allowance - taken;
          if !allowance < 0 then begin
            Domain.DLS.set exhausted_allowance (Some allowance);
            steps_exhausted ()
          end
        end) (Domain.DLS.get allowances)
  end

let step control = charge control 1

let detached ~steps action =
  if steps < 1 then invalid_arg "a detached step count must be positive";
  let count = Atomic.make steps in
  let previous = Domain.DLS.get detachment in
  let next = Some (count, Atomic.get generations) in
  let finally () = Domain.DLS.set detachment previous in
  match protect_scope ~finally (fun () -> Domain.DLS.set detachment next; action ()) with
  | result -> Some result
  | exception Resource_limit {cause = Control_exception.Steps; _}
    when (match Domain.DLS.get exhausted_count with Some exhausted -> exhausted == count | None -> false) -> None

let limited ~steps action =
  if steps < 1 then invalid_arg "a limited step count must be positive";
  let allowance = ref steps in
  let previous = Domain.DLS.get allowances in
  let next = (allowance, Atomic.get generations) :: previous in
  let finally () = Domain.DLS.set allowances previous in
  match protect_scope ~finally (fun () -> Domain.DLS.set allowances next; action ()) with
  | result -> Some result
  | exception Resource_limit {cause = Control_exception.Steps; _}
    when (match Domain.DLS.get exhausted_allowance with Some exhausted -> exhausted == allowance | None -> false) -> None

let bounded_proposal ?spent ~allowance ~charge control search =
  if charge < 1 then invalid_arg "proposal charge must be positive";
  for _ = 1 to charge do step control done;
  let exception Exhausted in
  let remaining = ref allowance in
  let report () = Option.iter (fun spent -> spent (allowance - !remaining)) spent in
  match work_limit remaining ~exhausted:(fun () -> Exhausted) control (fun _ -> search ()) with
  | result -> report (); Some result
  | exception Exhausted -> report (); None

let tracing control =
  let control = current control in
  (Atomic.get control.details && Option.is_some control.config.trace) || Proof_trace.events ()

let quiet control = Atomic.set (current control).details false

let used control = let control = current control in control.config.max_steps - Atomic.get control.remaining

let report control ~engine message =
  let control = current control in
  if Proof_trace.events () then Proof_trace.event Proof_trace.Event engine (fun () -> String.trim message);
  match control.config.trace with
  | None -> ()
  | Some report -> report {engine; message}

let forward_trace control event =
  match (current control).config.trace with
  | None -> ()
  | Some report -> report event

let worker ?(every_step = false) control ~cancelled ~trace =
  let control = current control in
  {control with config = {control.config with cancelled; trace}; every_step;
                generation = Atomic.fetch_and_add generations 1 + 1}

let has_trace control = Option.is_some (current control).config.trace
