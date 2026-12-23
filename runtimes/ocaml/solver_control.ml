(* Generated code steps at the head of every loop and recursive call, far more
   often than a host needs to observe its budget or cancellation. Counting in
   the scope and charging whole batches keeps the host's callback and its
   shared accounting off the native fast path. *)
let batch = 64

type counter = { mutable pending : int }

type scope = { charge : int -> unit; note : string -> unit; counter : counter }

(* A scope with the local-state array of the domain that installed it, and
   the scope's counter, which every entry of the scope shares, so that
   counting inline needs no load of the scope. *)
type entry = { owner : Obj.t; counter : counter; scope : scope }

(* The domain's local-state array: [Domain.DLS] keeps it with the domain and
   replaces it only to grow it. This is OCaml 5's [%dls_get] primitive, the
   one [Domain.DLS] itself reads; it is not part of the documented standard
   library, so a change of runtime must keep it or replace this test. *)
external domain_state : unit -> Obj.t = "%dls_get"

let active = Domain.DLS.new_key (fun () -> None)

(* The entry most recently used on some domain. Every domain reads and
   writes it without synchronisation, which OCaml 5 keeps memory-safe; each
   value it holds is an immutable entry, and a domain counts in an entry's
   scope only when the entry's owner is that domain's own local-state
   array, which no other live domain has and which the entry keeps alive.
   Any other entry sends the step to the domain's own scope, which it then
   publishes. The initial entry's owner is no domain's. *)
let nobody =
  let counter = { pending = 0 } in
  { owner = Obj.repr (ref ()); counter; scope = { charge = ignore; note = ignore; counter } }
let current = ref nobody

let flush (scope : scope) =
  let pending = scope.counter.pending in
  if pending > 0 then begin
    scope.counter.pending <- 0;
    scope.charge pending
  end

let with_charge ?(note = ignore) ~charge action =
  (* A nested scope charges its caller's hook and then its own, and reports
     to both observers, so that its own bound and deadline hold while its
     caller's still do. *)
  let enclosing = Domain.DLS.get active in
  let charge, note = match enclosing with
    | None -> charge, note
    | Some outer ->
        (fun steps -> outer.scope.charge steps; charge steps),
        (fun text -> note text; outer.scope.note text) in
  (* Allocate the scope before installation, then clear it before any
     exception bookkeeping can allocate during resource exhaustion. A
     failed action's exception is never masked by the remainder's charge.
     The domain's entry leaves [current] with the scope, on entering and on
     leaving it, so that no step after it counts in a scope that is not in
     force; the caller's scope is installed again. *)
  let counter = {pending = 0} in
  let scope = {charge; note; counter} in
  let installed = Some {owner = domain_state (); counter; scope} in
  let leave_current () = if (!current).owner == domain_state () then current := nobody in
  let restore () = Domain.DLS.set active enclosing; leave_current () in
  (* Entering a scope leaves the entry of the caller's, which this domain
     may have published, so that the scope's own steps are counted in it. *)
  match (Domain.DLS.set active installed; leave_current (); action ()) with
  | value -> restore (); flush scope; value
  | exception error ->
      restore ();
      let backtrace = Printexc.get_raw_backtrace () in
      (match flush scope with () -> () | exception _ -> ());
      Printexc.raise_with_backtrace error backtrace

let unbudgeted action = with_charge ~charge:ignore action

let count (scope : scope) steps =
  let pending = scope.counter.pending + steps in
  if pending < batch then scope.counter.pending <- pending
  else begin
    scope.counter.pending <- 0;
    scope.charge pending
  end

(* The domain's own scope, published as the current entry; an entry made
   before the domain's local state grew is made afresh. *)
let publish entry =
  let owner = domain_state () in
  let entry = if entry.owner == owner then entry else begin
      let entry = {entry with owner} in
      Domain.DLS.set active (Some entry);
      entry
    end in
  current := entry;
  entry.scope

let[@inline never] step_installed () = match Domain.DLS.get active with
  | Some entry -> count (publish entry) 1
  | None -> invalid_arg "native solver: no work-control scope is installed"

let step () =
  let entry = !current in
  if entry.owner == domain_state () then count entry.scope 1 else step_installed ()

let[@inline never] charge_installed steps = match Domain.DLS.get active with
  | Some entry -> count (publish entry) steps
  | None -> ()

let charge steps =
  if steps > 0 then begin
    let entry = !current in
    if entry.owner == domain_state () then count entry.scope steps else charge_installed steps
  end
  else if steps < 0 then invalid_arg "native solver: a negative charge"

let note text = match Domain.DLS.get active with
  | Some entry -> entry.scope.note text
  | None -> ()
