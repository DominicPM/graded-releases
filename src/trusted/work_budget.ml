(** Resource accounting has no logical state and grants no kernel authority.

    [until_poll] counts the charges left before the scope polls again, so a
    scope polls once every [poll_every] charges; every charge still spends one
    unit of [remaining], so the bound on work is exact. [observe] is what
    the scope runs at the same cadence over work that is not charged. *)

[@@@warning "+4"]
type t = { mutable remaining : int; mutable until_poll : int; poll_every : int; poll : unit -> unit;
           observe : (unit -> unit) option; observing : bool }

exception Exhausted

let scopes = Domain.DLS.new_key (fun () -> [])

(** The number of scopes open in all domains.  While it is zero no domain
    has a scope, so {!step} returns without reading domain-local state; this
    is the common case, as only the kernel service opens scopes.  Every
    kernel step in every domain reads it and each scope opened writes it, so
    it sits alone in its cache line. *)
let open_scopes = Atomic.make_contended 0

let active () = not (List.is_empty (Domain.DLS.get scopes))

let rec charge = function
  | [] -> ()
  | scope :: parents ->
      scope.until_poll <- scope.until_poll - 1;
      (* The last charge of a budget polls whatever the cadence, so that a
         cancellation pending when the budget runs out still takes
         precedence, as it did when every charge polled. *)
      if scope.until_poll <= 0 || scope.remaining = 0 then begin
        scope.until_poll <- scope.poll_every;
        scope.poll ()
      end;
      if scope.remaining = 0 then raise Exhausted;
      scope.remaining <- scope.remaining - 1;
      charge parents

let step () = if Atomic.get open_scopes > 0 then charge (Domain.DLS.get scopes)

(* [count] charges, as [count] steps make them: a step that neither polls
   nor exhausts any scope only decrements, so the steps before the next
   one that does are taken together, and that one is taken as ever. *)
let charge count =
  let quiet scope = min (scope.until_poll - 1) scope.remaining in
  let rec go count =
    if count > 0 && Atomic.get open_scopes > 0 then
      match Domain.DLS.get scopes with
      | [] -> ()
      | active ->
          let together = List.fold_left (fun least scope -> min least (quiet scope)) count active in
          if together > 0 then begin
            List.iter (fun scope ->
                scope.until_poll <- scope.until_poll - together;
                scope.remaining <- scope.remaining - together) active;
            go (count - together)
          end
          else begin
            charge active;
            go (count - 1)
          end in
  go count

(** Uncharged work runs under a scope for each active one that observes,
    which never runs out and polls only the observation, at the cadence of
    the scope it stands for. Reuse observers in nested uncharged work so
    their polling cadence continues across the inner scope. *)
let uncharged action =
  match Domain.DLS.get scopes with
  | [] -> action ()
  | active ->
      let observers = List.filter_map (fun scope ->
          if scope.observing then Some scope
          else Option.map (fun observe ->
              {remaining = max_int; until_poll = scope.poll_every; poll_every = scope.poll_every;
               poll = observe; observe = None; observing = true}) scope.observe) active in
      Domain.DLS.set scopes observers;
      match action () with
      | value -> Domain.DLS.set scopes active; value
      | exception error -> Domain.DLS.set scopes active; raise error

(** A scope that never polls nor runs out, which counts the charges below it
    by what it has left. *)
let measured action =
  let parents = Domain.DLS.get scopes in
  let counter = {remaining = max_int; until_poll = max_int; poll_every = max_int; poll = ignore;
                 observe = None; observing = false} in
  let finally () = Domain.DLS.set scopes parents; Atomic.decr open_scopes in
  Atomic.incr open_scopes;
  Domain.DLS.set scopes (counter :: parents);
  match action () with
  | value -> finally (); value, max_int - counter.remaining
  | exception error -> finally (); raise error

let with_limit ~steps ?(poll_every = 1) ?observe ~poll action =
  if steps < 1 then invalid_arg "work budget must be positive";
  if poll_every < 1 then invalid_arg "polling cadence must be positive";
  let parents = Domain.DLS.get scopes in
  let nested = {remaining = steps; until_poll = poll_every; poll_every; poll; observe; observing = false} :: parents in
  let owned = ref false in
  let finally () =
    if !owned then (Domain.DLS.set scopes parents; Atomic.decr open_scopes) in
  let run () =
    Atomic.incr open_scopes;
    owned := true;
    Domain.DLS.set scopes nested;
    step ();
    action () in
  match run () with
  | value -> finally (); value
  | exception error -> finally (); raise error
