(** Resource accounting has no logical state and grants no kernel authority.

    [until_poll] counts the charges left before the scope polls again, so a
    scope polls once every [poll_every] charges; every charge still spends one
    unit of [remaining], so the bound on work is exact. [observe] is what
    the scope runs at the same cadence over work that is not charged. *)

[@@@warning "+4"]
type t = { mutable remaining : int; mutable until_poll : int; poll_every : int; poll : unit -> unit;
           observe : (unit -> unit) option; observing : bool }

(** A domain's open scopes, innermost first, and a countdown by which most
    charges leave them alone.  [quiet] charges may still be taken before any
    active scope polls or runs out; a charge taken from it adds to [taken]
    instead of walking the scopes, and {!settle} later takes [taken] from
    every scope at once, as many single charges would have, none of them
    polling or exhausting a scope.  So the scopes' fields are exact whenever
    they are read, which is only after settling.  [charging] is set while a
    charge walks the scopes and may run their polls: until it returns,
    [quiet] stays zero, so that a charge a poll makes walks the scopes too,
    exactly as it did before there was a countdown. *)
type domain = { mutable active : t list; mutable quiet : int; mutable taken : int; mutable charging : bool }

exception Exhausted

let domains = Domain.DLS.new_key (fun () -> {active = []; quiet = max_int; taken = 0; charging = false})

(** The number of scopes open in all domains.  While it is zero no domain
    has a scope, so {!step} returns without reading domain-local state; this
    is the common case, as only the kernel service opens scopes.  Every
    kernel step in every domain reads it and each scope opened writes it, so
    it sits alone in its cache line. *)
let open_scopes = Atomic.make_contended 0

let active () = not (List.is_empty (Domain.DLS.get domains).active)

(* The charges a scope takes before one polls it or finds it exhausted. *)
let quiet scope = min (scope.until_poll - 1) scope.remaining

let settle domain =
  let taken = domain.taken in
  if taken > 0 then begin
    domain.taken <- 0;
    List.iter (fun scope ->
        scope.until_poll <- scope.until_poll - taken;
        scope.remaining <- scope.remaining - taken) domain.active
  end

(* Settle, then count down as far as every active scope allows. *)
let rearm domain =
  settle domain;
  domain.quiet <- if domain.charging then 0
    else List.fold_left (fun least scope -> min least (quiet scope)) max_int domain.active

(* Replace the active scopes, charges taken so far going to the old ones. *)
let enter domain scopes =
  settle domain;
  domain.active <- scopes;
  rearm domain

let rec charge_scopes = function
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
      charge_scopes parents

(* One charge that some scope must see: it polls a scope or exhausts one. *)
let walk domain =
  settle domain;
  let outer = domain.charging in
  domain.charging <- true;
  domain.quiet <- 0;
  match charge_scopes domain.active with
  | () -> domain.charging <- outer; rearm domain
  | exception error -> domain.charging <- outer; rearm domain; raise error

let step () =
  if Atomic.get open_scopes > 0 then begin
    let domain = Domain.DLS.get domains in
    if domain.quiet > 0 then begin
      domain.quiet <- domain.quiet - 1;
      domain.taken <- domain.taken + 1
    end
    else walk domain
  end

(* [count] charges, as [count] steps make them: the quiet ones together,
   and each that polls or exhausts a scope as ever. *)
let charge count =
  if count > 0 && Atomic.get open_scopes > 0 then begin
    let domain = Domain.DLS.get domains in
    let rec go count =
      if count > 0 then
        if domain.quiet > 0 then begin
          let together = min count domain.quiet in
          domain.quiet <- domain.quiet - together;
          domain.taken <- domain.taken + together;
          go (count - together)
        end
        else begin
          walk domain;
          go (count - 1)
        end in
    go count
  end

(** Uncharged work runs under a scope for each active one that observes,
    which never runs out and polls only the observation, at the cadence of
    the scope it stands for. Reuse observers in nested uncharged work so
    their polling cadence continues across the inner scope. *)
let uncharged action =
  let domain = Domain.DLS.get domains in
  match domain.active with
  | [] -> action ()
  | active ->
      let observers = List.filter_map (fun scope ->
          if scope.observing then Some scope
          else Option.map (fun observe ->
              {remaining = max_int; until_poll = scope.poll_every; poll_every = scope.poll_every;
               poll = observe; observe = None; observing = true}) scope.observe) active in
      enter domain observers;
      match action () with
      | value -> enter domain active; value
      | exception error -> enter domain active; raise error

(** A scope that never polls nor runs out, which counts the charges below it
    by what it has left. *)
let measured action =
  let domain = Domain.DLS.get domains in
  let parents = domain.active in
  let counter = {remaining = max_int; until_poll = max_int; poll_every = max_int; poll = ignore;
                 observe = None; observing = false} in
  let finally () = enter domain parents; Atomic.decr open_scopes in
  Atomic.incr open_scopes;
  enter domain (counter :: parents);
  match action () with
  | value -> finally (); value, max_int - counter.remaining
  | exception error -> finally (); raise error

let with_limit ~steps ?(poll_every = 1) ?observe ~poll action =
  if steps < 1 then invalid_arg "work budget must be positive";
  if poll_every < 1 then invalid_arg "polling cadence must be positive";
  let domain = Domain.DLS.get domains in
  let parents = domain.active in
  let nested = {remaining = steps; until_poll = poll_every; poll_every; poll; observe; observing = false} :: parents in
  let owned = ref false in
  let finally () =
    if !owned then (enter domain parents; Atomic.decr open_scopes) in
  let run () =
    Atomic.incr open_scopes;
    owned := true;
    enter domain nested;
    step ();
    action () in
  match run () with
  | value -> finally (); value
  | exception error -> finally (); raise error
