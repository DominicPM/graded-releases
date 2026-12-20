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
  Printf.sprintf "%d MiB live, %d MiB heap (peak %d MiB), %s footprint (peak %s), %s swap in use"
    (stat.live_words * word / mib) (stat.heap_words * word / mib) (stat.top_heap_words * word / mib)
    (measured (Graded_host.Process_memory.footprint_bytes ()))
    (measured (Graded_host.Process_memory.peak_footprint_bytes ()))
    (match Graded_host.Process_memory.swap_used_bytes () with 0 -> "no" | bytes -> measured bytes)

let write text = ignore (Unix.write_substring Unix.stderr text 0 (String.length text))

(* How often the heartbeat's domain looks for a request, in seconds. *)
let request_poll = 0.1

let watch heartbeat ?(tick = 5.) ?(on_tick = ignore) ~quiet ~request action =
  let tick = max 0.2 tick in
  (* The handler only records the request. A snapshot takes locks that the
     code the signal interrupted may hold, so the heartbeat's own domain
     takes it, as it runs the ticks. *)
  let requested = Atomic.make false and stopped = Atomic.make false in
  let previous_request = Sys.signal Sys.sigusr1 (Sys.Signal_handle (fun _ -> Atomic.set requested true)) in
  let beat () =
    let next = ref tick in
    while not (Atomic.get stopped) do
      Unix.sleepf (Float.min request_poll tick);
      let now = elapsed heartbeat in
      if Atomic.exchange requested false then request now;
      if now >= !next then begin
        next := now +. tick;
        on_tick now;
        if now -. Atomic.get heartbeat.last_report >= quiet_after then begin
          quiet now;
          Atomic.set heartbeat.last_report now
        end
      end
    done in
  let beating = Graded.Domain_budget.spawn beat in
  let finish () =
    Atomic.set stopped true;
    Fun.protect (fun () -> Domain.join beating) ~finally:(fun () -> Sys.set_signal Sys.sigusr1 previous_request) in
  match action () with
  | result -> finish (); result
  | exception error ->
      let trace = Printexc.get_raw_backtrace () in
      (try finish () with failure when not (Graded.Control_exception.is_control failure) -> ());
      Printexc.raise_with_backtrace error trace
