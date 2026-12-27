[@@@warning "+4"]

(** A long run's heartbeat; see the interface. *)

type t = {started : Deadline.timer; last_report : float Atomic.t}

let start () = {started = Deadline.start (); last_report = Atomic.make 0.}

let elapsed heartbeat = Deadline.elapsed heartbeat.started

let reported heartbeat = Atomic.set heartbeat.last_report (elapsed heartbeat)

let quiet_after = 15.

let memory () =
  let mib = 1024 * 1024 and word = Sys.word_size / 8 in
  let stat = Gc.quick_stat () in
  let measured bytes = if bytes > 0 then Printf.sprintf "%d MiB" (bytes / mib) else "unknown" in
  let usage = Graded.Runtime_memory.usage () in
  let budget = match usage.limit_bytes with
    | None -> "no budget"
    | Some bytes ->
        Printf.sprintf "a budget of %d MiB live%s" (bytes / mib)
          (match usage.footprint_stop_bytes with
           | Some stop -> Printf.sprintf " and a stop at %d MiB footprint" (stop / mib)
           | None -> "") in
  let pauses = match Graded.Runtime_memory.pauses () with
    | {count = 0; _} -> ""
    | {count; longest; latest = _} ->
        Printf.sprintf "; %d collection%s stopped every domain for %.1f s in all%s" count (if count = 1 then "" else "s")
          (Graded.Runtime_memory.stopped_seconds ()) (match longest with
              | Some longest when count > 1 -> Printf.sprintf ", the longest %.1f s" longest.seconds
              | Some _ | None -> "") in
  Printf.sprintf "%d MiB live, %d MiB heap (peak %d MiB), %s footprint (peak %s), %s swap in use, %s%s"
    (stat.live_words * word / mib) (stat.heap_words * word / mib) (stat.top_heap_words * word / mib)
    (measured (Graded_host.Process_memory.footprint_bytes ()))
    (measured (Graded_host.Process_memory.peak_footprint_bytes ()))
    (match Graded_host.Process_memory.swap_used_bytes () with 0 -> "no" | bytes -> measured bytes)
    budget pauses

(* A standard error whose reader has gone takes nothing more: the run goes on,
   and its exit status still tells the outcome. *)
let write text =
  try ignore (Unix.write_substring Unix.stderr text 0 (String.length text))
  with Unix.Unix_error ((Unix.EPIPE | Unix.EBADF), _, _) -> Graded.Stderr_line.lost ()

(* The signals whose handlers raise in the code they interrupt, such as
   Ctrl-C's [Sys.Break]. A handler runs on whichever domain first notices a
   signal its thread does not block, so the heartbeat's domain blocks them:
   raised there, they would stop the heartbeat rather than the run. *)
let interrupts = [Sys.sigint; Sys.sigterm; Sys.sighup]

(* How often the heartbeat's domain looks for a request, in seconds. *)
let request_poll = 0.1

(* Which kind of restraint holds work back, so that a change of reason is
   reported and the same reason is not. *)
let restraint_kind = function
  | Graded.Runtime_memory.Near_budget _ -> 0
  | Graded.Runtime_memory.Host_live _ -> 1
  | Graded.Runtime_memory.Host_footprint _ -> 2
  | Graded.Runtime_memory.Host_available _ -> 3

let report_restraint label state now =
  match Graded.Runtime_memory.restraint (), !state with
  | None, None -> ()
  | None, Some (_, since) ->
      state := None;
      write (Printf.sprintf "%s: memory no longer holds new work back, after %.0f s\n" label (now -. since))
  | Some restraint, Some (kind, _) when restraint_kind restraint = kind -> ()
  | Some restraint, previous ->
      let since = match previous with Some (_, since) -> since | None -> now in
      state := Some (restraint_kind restraint, since);
      write (Printf.sprintf "%s: memory holds new work back, so that theory checks, page preparation and image \
                             encoding start one at a time beside work under way: %s\n"
               label (Graded.Runtime_memory.describe_restraint restraint))

let watch heartbeat ?(label = "graded_cli") ?(tick = 5.) ?(on_tick = ignore) ~quiet ~request action =
  let tick = max 0.2 tick in
  let restrained = ref None in
  (* The handler only records the request. A snapshot takes locks that the
     code the signal interrupted may hold, so the heartbeat's own domain
     takes it, as it runs the ticks. *)
  let requested = Atomic.make false and stopped = Atomic.make false in
  let previous_request = Sys.signal Sys.sigusr1 (Sys.Signal_handle (fun _ -> Atomic.set requested true)) in
  let beat () =
    ignore (Thread.sigmask Unix.SIG_BLOCK interrupts);
    let next = ref tick in
    while not (Atomic.get stopped) do
      Unix.sleepf (Float.min request_poll tick);
      let now = elapsed heartbeat in
      if Atomic.exchange requested false then request now;
      if now >= !next then begin
        next := now +. tick;
        report_restraint label restrained now;
        on_tick now;
        if now -. Atomic.get heartbeat.last_report >= quiet_after then begin
          quiet now;
          Atomic.set heartbeat.last_report now
        end
      end
    done in
  (* Blocked around the spawn too, so that none reaches the new domain before
     [beat] runs. Unblocking runs the handler of any that arrived meanwhile,
     so it is part of the action. *)
  let unblocked = Thread.sigmask Unix.SIG_BLOCK interrupts in
  let unblock () = ignore (Thread.sigmask Unix.SIG_SETMASK unblocked) in
  let beating = try Graded.Domain_budget.spawn beat with error -> unblock (); raise error in
  let finish () =
    Atomic.set stopped true;
    Fun.protect (fun () -> Domain.join beating) ~finally:(fun () -> Sys.set_signal Sys.sigusr1 previous_request) in
  match unblock (); action () with
  | result -> finish (); result
  | exception error ->
      let trace = Printexc.get_raw_backtrace () in
      (try finish () with failure when not (Graded.Control_exception.is_control failure) -> ());
      Printexc.raise_with_backtrace error trace
