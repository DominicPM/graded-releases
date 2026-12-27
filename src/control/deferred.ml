[@@@warning "+4"]

(* A kept value holds neither the owner nor the computation, so it compares,
   hashes and marshals as the value itself does, as a forced lazy value
   does. While a value is pending, [owner] is the domain computing it. *)
type 'a cell = Kept of 'a | Pending of { owner : Domain.id option Atomic.t; compute : unit -> 'a }

type 'a t = 'a cell Atomic.t

let defer compute = Atomic.make (Pending { owner = Atomic.make None; compute })

let settled value = Atomic.make (Kept value)

let peek deferred = match Atomic.get deferred with
  | Kept value -> Some value
  | Pending _ -> None

(* The owners of the values this domain is computing, innermost first: a
   computation that forces one of them forces its own value. *)
let computing : Domain.id option Atomic.t list Domain.DLS.key = Domain.DLS.new_key (fun () -> [])

(* [value], unless another domain kept one first, which is then the value
   every domain reads. *)
let rec keep deferred value =
  match Atomic.get deferred with
  | Kept first -> first
  | Pending _ as current -> if Atomic.compare_and_set deferred current (Kept value) then value else keep deferred value

(* The computation charges no work: a deferred value is shared by every
   proof, theory and domain that reads it, so charging it to whichever
   proof happens to force it first would make that proof's cost depend on
   what was checked before it. The scopes that observe cancellation still
   poll at their cadence within it ({!Work_budget.uncharged}). *)
let compute_within owner compute =
  let held = Domain.DLS.get computing in
  Domain.DLS.set computing (owner :: held);
  Fun.protect ~finally:(fun () -> Domain.DLS.set computing held) (fun () -> Work_budget.uncharged compute)

(* Wait while another domain computes the value: [Some value] once it is
   kept, [None] once its owner gives up. The wait charges no work, but the
   scopes that observe cancellation still poll at their cadence, so a
   cancelled waiter stops waiting. *)
let wait deferred owner =
  Work_budget.uncharged (fun () ->
      let rec poll pause =
        match Atomic.get deferred with
        | Kept value -> Some value
        | Pending _ when Option.is_none (Atomic.get owner) -> None
        | Pending _ ->
            Work_budget.step ();
            Unix.sleepf pause;
            poll (Float.min 0.01 (pause *. 2.)) in
      poll 0.0001)

(* A value missing when first forced is computed by one domain, its owner,
   outside any lock; a domain that finds another computing it waits for
   that, unless it is itself computing a deferred value, which another
   domain may in turn be waiting for: it computes the value too, rather than
   risk waiting in a cycle, and the first value kept is everyone's. *)
let rec force deferred =
  match Atomic.get deferred with
  | Kept value -> value
  | Pending { owner; compute } ->
      if List.memq owner (Domain.DLS.get computing) then raise Lazy.Undefined;
      if Atomic.compare_and_set owner None (Some (Domain.self ())) then
        match compute_within owner compute with
        | value -> keep deferred value
        | exception error ->
            let trace = Printexc.get_raw_backtrace () in
            Atomic.set owner None;
            Printexc.raise_with_backtrace error trace
      else if Domain.DLS.get computing <> [] then keep deferred (compute_within owner compute)
      else
        match wait deferred owner with
        | Some value -> value
        | None -> force deferred
