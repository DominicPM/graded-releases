[@@@warning "+4"]

(** Occupied major data is shared across domains. Read counters without
    walking the object graph, stopping the world or collecting on each poll. *)
type budget_source = Explicit | Disabled

type usage = { heap_bytes : int; live_bytes : int; estimated_live_bytes : int; limit_bytes : int option;
               budget_source : budget_source; footprint_bytes : int option; physical_bytes : int option;
               available_bytes : int option; major_collections : int; minor_collections : int }

type exhaustion = Live_data of { live_bytes : int; budget_bytes : int }

let mebibyte = 1024 * 1024

let limit = Atomic.make None
let source = Atomic.make Disabled
type sample = { epoch : unit ref; collections : int; live : int; allocated : int }
let sample : sample option Atomic.t = Atomic.make None
(* One scalar counter cell per domain: polling must not allocate an option
   and tuple just to replace the preceding sample. No request data is stored. *)
type allocation_counter = { mutable epoch : unit ref; mutable current : float }
let allocations = Domain.DLS.new_key (fun () -> {epoch = ref (); current = 0.})
let word_bytes = Sys.word_size / 8

(* A live-data confirmation contains only counters, a collection timestamp
   and how long the collection took. Allocation since a GC includes garbage
   and cannot itself prove exhaustion. *)
type confirmation = { budget : int option; collections : int; live : int; at : float; took : float }
let confirmation : confirmation option Atomic.t = Atomic.make None
let collection_lock = Mutex.create ()

(* A full collection of a large heap stops every domain for seconds, so the
   throttle grows with the live data it last found: 5 s, or 2 s per GiB. *)
let collection_interval live = Float.max 5. (2. *. float_of_int live /. float_of_int (1024 * 1024 * 1024))

(* The operating system's measurements. The footprint and the memory the
   host has available are sampled at most every 250 ms; integer atomics
   keep a cached poll from allocating a sample. *)
type host = { physical : int; footprint : unit -> int; available : unit -> int }
let host : host option Atomic.t = Atomic.make None
let footprint_at = Atomic.make 0
let footprint_sample = Atomic.make 0
let available_at = Atomic.make 0
let available_sample = Atomic.make 0
let footprint_lifetime_ms = 250

(* The share of physical memory at which a footprint is relieved. *)
let pressure_percent = 45

(* The share of physical memory at which a footprint is dangerous, and at
   which the footprint live data implies restrains work: well above relief,
   where a process that keeps growing pushes the host into swapping. *)
let danger_percent = 70

(* The share of physical memory at which a footprint restrains work whatever
   live data a collection last confirmed: live data can grow between
   confirmations, and a footprint this large leaves the host no room. *)
let backstop_percent = 85

(* The share of physical memory the host must keep available, to every
   other process and the file cache, for work that holds memory to start
   beside work under way. Below it the host is near paging, whoever holds
   the memory, and a compaction affordable at a twentieth of the time comes
   too seldom to bound a footprint that grows by a third of the host in a
   few minutes of checking on every core. *)
let available_percent = 20

(* The runtime keeps released pools mapped until it compacts, so the
   footprint ratchets to its high-water mark. A footprint above the pressure
   threshold compacts at most once a minute, and lowers the space overhead
   until it recedes. The rest is measured from the last automatic
   compaction: one a caller asks for is the caller's choice, and holds
   automatic relief back for none of its own rest. *)
let compaction_interval = 60.
let last_compaction = Atomic.make Float.neg_infinity
(* A compaction stops the world for time proportional to the heap, so a long
   one earns a proportionately long rest: at most a twentieth of the time,
   by the last automatic compaction's duration. *)
let compaction_seconds = Atomic.make 0.
let compaction_rest () = Float.max compaction_interval (20. *. Atomic.get compaction_seconds)
let pressured_overhead = 40
let configured_overhead : int option Atomic.t = Atomic.make None

let rec baseline (stat : Gc.stat) =
  let before = Atomic.get sample in
  match before with
  | Some known when known.collections >= stat.major_collections -> known
  | _ ->
      let value = {epoch = ref (); collections = stat.major_collections; live = stat.live_words * word_bytes; allocated = 0} in
      if Atomic.compare_and_set sample before (Some value) then value else baseline stat

let estimated (stat : Gc.stat) =
  let base = baseline stat in
  (* quick_stat counters are sampled: direct major allocations between minor
     collections need the current domain's unsampled allocation counter. *)
  let _, _, current = Gc.counters () in
  let previous = Domain.DLS.get allocations in
  let bytes = if previous.epoch == base.epoch then
      Float.max 0. (current -. previous.current) *. float_of_int word_bytes else 0. in
  previous.epoch <- base.epoch;
  previous.current <- current;
  let delta = if bytes >= float_of_int max_int then max_int else int_of_float bytes in
  let rec charge () =
    match Atomic.get sample with
    | None -> base
    | Some state when state.epoch != base.epoch || delta = 0 -> state
    | Some state as before ->
        let allocated = if delta > max_int - state.allocated then max_int else state.allocated + delta in
        let after = {state with allocated} in
        if Atomic.compare_and_set sample before (Some after) then after else charge () in
  let state = charge () in
  if state.allocated > max_int - state.live then max_int else state.live + state.allocated

let install budget origin =
  Atomic.set limit budget;
  Atomic.set source origin;
  Atomic.set sample None;
  Atomic.set confirmation None

let configure ~mebibytes =
  if mebibytes < 0 || mebibytes > max_int / mebibyte then invalid_arg "memory limit must be a nonnegative number of MiB";
  if mebibytes = 0 then install None Disabled else install (Some (mebibytes * mebibyte)) Explicit

let install_host ~physical_bytes ~footprint ~available =
  Atomic.set host (if physical_bytes > 0 then Some {physical = physical_bytes; footprint; available} else None);
  Atomic.set footprint_at 0;
  Atomic.set available_at 0

let sampled ~at ~sample measure =
  let now = int_of_float (Unix.gettimeofday () *. 1000.) and taken = Atomic.get at in
  if now >= taken && now - taken < footprint_lifetime_ms then Atomic.get sample
  else (
    let bytes = max 0 (measure ()) in
    (* Publish the sample before its time: a reader that sees the new time
       also sees the new sample. *)
    Atomic.set sample bytes;
    Atomic.set at now;
    bytes)

let footprint_of known = sampled ~at:footprint_at ~sample:footprint_sample known.footprint
let available_of known = sampled ~at:available_at ~sample:available_sample known.available

(* Whether the footprint has reached a share of physical memory: pressure to
   relieve, whether or not a budget is configured, and never a refusal. *)
let footprint_reached percent =
  match Atomic.get host with
  | Some known -> footprint_of known >= known.physical / 100 * percent
  | None -> false

let usage () =
  let stat = Gc.quick_stat () in
  let known = Atomic.get host in
  {heap_bytes = stat.heap_words * word_bytes; live_bytes = stat.live_words * word_bytes;
   estimated_live_bytes = estimated stat; limit_bytes = Atomic.get limit; budget_source = Atomic.get source;
   footprint_bytes = (match known with
       | Some known -> (match footprint_of known with 0 -> None | bytes -> Some bytes)
       | None -> None);
   physical_bytes = Option.map (fun known -> known.physical) known;
   available_bytes = (match known with
       | Some known -> (match available_of known with 0 -> None | bytes -> Some bytes)
       | None -> None);
   major_collections = stat.major_collections; minor_collections = stat.minor_collections}

(* Searches poll the guard every few dozen charges. [Gc.quick_stat] gathers
   every domain's counters, so polls share one sample for a short while; the
   estimate still adds the polling domain's own allocation since. *)
let polled_stat : (int * Gc.stat) option Atomic.t = Atomic.make None
let polled_lifetime_ms = 20

let polled () =
  let now = int_of_float (Unix.gettimeofday () *. 1000.) in
  match Atomic.get polled_stat with
  | Some (at, stat) when now >= at && now - at < polled_lifetime_ms -> stat
  | _ -> let stat = Gc.quick_stat () in Atomic.set polled_stat (Some (now, stat)); stat

let at numerator denominator =
  match Atomic.get limit with
  | None -> false
  | Some limit -> estimated (polled ()) >= (limit / denominator) * numerator

let footprint_pressured () = footprint_reached pressure_percent

(* Live data near a budget asked for holds work back, and so does live data
   near exhausting the host. A footprint is not such pressure below the
   backstop: beyond live data it is free space the runtime keeps mapped
   until it compacts, which running less work beside it returns none of and
   new work reuses before the footprint grows, so it is relieved by
   compacting ({!reclaim}). *)
let footprint_dangerous () = footprint_reached danger_percent

(* The runtime lets free space grow to [space_overhead] percent of live data
   before it collects, so live data implies a footprint that much larger:
   live data restrains work once that footprint would reach
   [danger_percent] of physical memory, rather than once live data alone
   does, by when the footprint is already beyond physical memory. *)
let implied_limit known = known.physical / (100 + max 0 (Gc.get ()).space_overhead) * danger_percent

(* A collection's live sample stands for a rest after it, during which live
   data alone forces no other: at most a twentieth of the time, and at least
   a minute. *)
let fresh (known : confirmation) now = now >= known.at && now -. known.at < Float.max compaction_interval (20. *. known.took)

(* What live data the host's limit is judged by: the live data a fresh
   collection confirmed, or, without one, the estimate, which counts what
   was allocated since the last major collection, garbage among it. The
   occupancy a major collection samples includes garbage it has not yet
   swept, as much as the space overhead allows, so the estimate alone would
   count the overhead twice and hold work back from garbage. Only an
   estimate beyond the limit is confirmed: live data is no more than it. *)
let host_live known =
  let limit = implied_limit known and estimate = estimated (polled ()) in
  if estimate < limit then None
  else match Atomic.get confirmation with
    | Some confirmed when fresh confirmed (Unix.gettimeofday ()) ->
        if confirmed.live >= limit then Some (confirmed.live, true) else None
    | Some _ | None -> Some (estimate, false)

let live_dangerous () =
  match Atomic.get host with
  | Some known -> Option.is_some (host_live known)
  | None -> false

let footprint_restraining () = footprint_reached backstop_percent

(* Whether the host, as it reports, has less than [available_percent] of its
   memory available; never when it does not report it. *)
let host_short_of known =
  match available_of known with
  | 0 -> false
  | available -> available < known.physical / 100 * available_percent

let host_short () = match Atomic.get host with Some known -> host_short_of known | None -> false

let pressured () = at 3 4 || live_dangerous () || footprint_restraining () || host_short ()

type restraint =
  | Near_budget of { estimated_bytes : int; budget_bytes : int }
  | Host_live of { live_bytes : int; confirmed : bool; implied_percent : int }
  | Host_footprint of { footprint_bytes : int; physical_bytes : int }
  | Host_available of { available_bytes : int; physical_bytes : int }

let restraint () =
  let known = Atomic.get host in
  match Atomic.get limit, known with
  | Some budget, _ when at 3 4 -> Some (Near_budget {estimated_bytes = estimated (polled ()); budget_bytes = budget})
  | _, Some known ->
      (match host_live known with
       | Some (live, confirmed) ->
           let overhead = max 0 (Gc.get ()).space_overhead in
           let implied = float_of_int live *. float_of_int (100 + overhead) /. float_of_int known.physical in
           Some (Host_live {live_bytes = live; confirmed; implied_percent = int_of_float (Float.round implied)})
       | None when footprint_restraining () ->
           Some (Host_footprint {footprint_bytes = footprint_of known; physical_bytes = known.physical})
       | None when host_short_of known ->
           Some (Host_available {available_bytes = available_of known; physical_bytes = known.physical})
       | None -> None)
  | _, None -> None

let gibibytes bytes = float_of_int bytes /. float_of_int (1024 * mebibyte)

let describe_restraint = function
  | Near_budget {estimated_bytes; budget_bytes} ->
      Printf.sprintf "estimated live data of %d MiB has reached three quarters of the configured budget of %d MiB"
        (estimated_bytes / mebibyte) (budget_bytes / mebibyte)
  | Host_live {live_bytes; confirmed = true; implied_percent} ->
      Printf.sprintf "live data of %.1f GiB, as a full collection confirmed, implies a footprint of %d%% of the \
                      host's memory with the free space the runtime keeps beside it, beyond %d%%"
        (gibibytes live_bytes) implied_percent danger_percent
  | Host_live {live_bytes; confirmed = false; implied_percent} ->
      Printf.sprintf "live data estimated at %.1f GiB, garbage allocated since the last collection included, implies \
                      a footprint of %d%% of the host's memory, beyond %d%%, until a full collection confirms it"
        (gibibytes live_bytes) implied_percent danger_percent
  | Host_footprint {footprint_bytes; physical_bytes} ->
      Printf.sprintf "the footprint is %d%% of the host's memory, beyond %d%%"
        (int_of_float (Float.round (100. *. float_of_int footprint_bytes /. float_of_int physical_bytes))) backstop_percent
  | Host_available {available_bytes; physical_bytes} ->
      Printf.sprintf "the host has %d%% of its memory available, below %d%%, whatever process holds the rest"
        (int_of_float (Float.round (100. *. float_of_int available_bytes /. float_of_int physical_bytes))) available_percent

let recovery = Domain.DLS.new_key (fun () -> false)

(* Publish the live sample of a collection just completed. Reseed the
   allocation estimate first, before another fast poll can charge
   precollection garbage to the new epoch. *)
let record budget ~took =
  let stat = Gc.quick_stat () in
  ignore (estimated stat);
  let confirmed = Some {budget; collections = stat.major_collections;
                        live = stat.live_words * word_bytes; at = Unix.gettimeofday (); took} in
  Atomic.set confirmation confirmed;
  confirmed

let full_collection budget =
  let started = Unix.gettimeofday () in
  Gc.full_major ();
  record budget ~took:(Float.max 0. (Unix.gettimeofday () -. started))

let collect_owned () =
  let budget = Atomic.get limit in
  let now = Unix.gettimeofday () in
  match Atomic.get confirmation with
  | Some known when known.budget = budget && now >= known.at && now -. known.at < collection_interval known.live -> Some known
  | _ -> full_collection budget

let collect () =
  (* Never wait for a collector: a poll may hold a theory or kernel-client
     lock that the collecting domain's pending callbacks need. The stack
     handler releases ownership before any exception/backtrace allocation. *)
  if not (Mutex.try_lock collection_lock) then Atomic.get confirmation
  else match collect_owned () with
    | confirmed -> Mutex.unlock collection_lock; confirmed
    | exception exn -> Mutex.unlock collection_lock; raise exn

(* The live data a completed collection confirms is above the threshold. *)
let confirmed_live numerator denominator =
  match Atomic.get limit with
  | None -> None
  | Some budget ->
      let threshold = (budget / denominator) * numerator in
      let before = estimated (polled ()) in
      if before < threshold then None
      else match collect () with
        | Some known when known.budget = Some budget && known.live >= threshold ->
            (* A busy or throttled confirmation refuses for its own completed
               GC epoch, and after it until a later completed collection
               samples live data below the threshold. A confirmation below
               the threshold defers refusal: allocation is not live data. *)
            let stat = Gc.quick_stat () in
            let latest = stat.live_words * word_bytes in
            if known.collections = stat.major_collections then Some (Live_data {live_bytes = known.live; budget_bytes = budget})
            else if latest >= threshold then Some (Live_data {live_bytes = latest; budget_bytes = budget})
            else None
        | _ -> None

let confirmed_pressure () = Option.is_some (confirmed_live 3 4)

let exhaustion () =
  if Domain.DLS.get recovery then None else confirmed_live 1 1

let exhausted () = Option.is_some (exhaustion ())

let describe_exhaustion = function
  | Live_data {live_bytes; budget_bytes} ->
      Printf.sprintf "live heap data is %d MiB, over its budget of %d MiB" (live_bytes / mebibyte) (budget_bytes / mebibyte)

let with_recovery action =
  let previous = Domain.DLS.get recovery in
  match (Domain.DLS.set recovery true; action ()) with
  | value -> Domain.DLS.set recovery previous; value
  | exception exn -> Domain.DLS.set recovery previous; raise exn

let compact_owned ~automatic =
  let started = Unix.gettimeofday () in
  Gc.compact ();
  let finished = Unix.gettimeofday () in
  let took = Float.max 0. (finished -. started) in
  if automatic then (
    Atomic.set compaction_seconds took;
    Atomic.set last_compaction finished);
  Atomic.set footprint_at 0;
  Atomic.set available_at 0;
  ignore (record (Atomic.get limit) ~took)

(* Explicit maintenance shares automatic collection ownership. In particular,
   a callback under the collector must never start another compaction. *)
let compact () =
  if not (Mutex.try_lock collection_lock) then false
  else match compact_owned ~automatic:false with
    | () -> Mutex.unlock collection_lock; true
    | exception exn -> Mutex.unlock collection_lock; raise exn

let automatic_compaction_can_relieve () =
  match Atomic.get host with
  | None -> false
  | Some known ->
      (* On a host with memory to spare, do not stop every domain when the
         latest live heap would still exceed the footprint backstop even
         after returning all free pools. Keep relief when the host is short
         of memory or cannot report its availability. *)
      available_of known < known.physical / 100 * available_percent
      || (polled ()).live_words * word_bytes < known.physical / 100 * backstop_percent

let relieve_owned () =
  if footprint_reached pressure_percent then (
    let settings = Gc.get () in
    if Option.is_none (Atomic.get configured_overhead) && settings.space_overhead > pressured_overhead then (
      Atomic.set configured_overhead (Some settings.space_overhead);
      Gc.set {settings with space_overhead = pressured_overhead});
    let now = Unix.gettimeofday () and last = Atomic.get last_compaction in
    if (now < last || now -. last >= compaction_rest ()) && automatic_compaction_can_relieve () then
      compact_owned ~automatic:true)
  else match Atomic.get configured_overhead with
    | Some overhead -> Atomic.set configured_overhead None; Gc.set {(Gc.get ()) with space_overhead = overhead}
    | None -> ()

(* Confirm an estimate that holds work back for the host's sake, once the
   last confirmation's rest has passed: the estimate counts garbage. *)
let confirm_owned () =
  match Atomic.get host with
  | Some known -> (match host_live known with
      | Some (_, false) -> ignore (full_collection (Atomic.get limit))
      | Some (_, true) | None -> ())
  | None -> ()

let reclaim () =
  (* The same nonblocking ownership as {!collect}: a compaction just
     published its sample, so the collections below are then throttled. *)
  if Mutex.try_lock collection_lock then
    match relieve_owned (); if at 3 4 then ignore (collect_owned ()); confirm_owned () with
    | () -> Mutex.unlock collection_lock
    | exception exn -> Mutex.unlock collection_lock; raise exn

(* Owners of disposable state, weakly, so that a registration keeps no cache
   alive. *)
let reliefs : (unit -> bool) list ref = ref []
let reliefs_lock = Mutex.create ()

let register_relief owner relieve =
  let weak = Weak.create 1 in
  Weak.set weak 0 (Some owner);
  let live () = match Weak.get weak 0 with
    | Some owner -> relieve owner; true
    | None -> false in
  Mutex.protect reliefs_lock (fun () -> reliefs := live :: !reliefs)

let last_relief = Atomic.make 0.

let relieve () =
  let now = Unix.gettimeofday () in
  let last = Atomic.get last_relief in
  if (confirmed_pressure () || footprint_pressured ()) && (now < last || now -. last >= 1.)
     && Atomic.compare_and_set last_relief last now then begin
    let reliefs_now = Mutex.protect reliefs_lock (fun () -> !reliefs) in
    let alive = List.filter (fun live -> try live () with error when not (Control_exception.is_control error) -> true) reliefs_now in
    if List.compare_lengths alive reliefs_now <> 0 then
      Mutex.protect reliefs_lock (fun () -> reliefs := List.filter (fun live -> List.memq live alive || not (List.memq live reliefs_now)) !reliefs)
  end
