[@@@warning "+4"]

(** A request loop's turns, timed; see the interface. Used by the loop's
    own domain only. *)

type t = {
  now : unit -> float;
  stopped : unit -> float;
  threshold : float;
  report : string -> unit;
  mutable started : float;  (** When the current turn began. *)
  mutable stopped_before : float;  (** [stopped ()] as it began. *)
  mutable stages : (string * float) list;  (** Its stages so far, each name once, with their seconds. *)
  mutable input : bool;  (** Whether it has answered a message. *)
  mutable reported : int;
  mutable longest : float;
}

let create ?(now = Unix.gettimeofday) ?(stopped = Graded.Runtime_memory.stopped_seconds)
    ~threshold ~report () =
  {now; stopped; threshold; report; started = now (); stopped_before = stopped (); stages = []; input = false;
   reported = 0; longest = 0.}

let record watch name seconds =
  let previous = Option.value ~default:0. (List.assoc_opt name watch.stages) in
  watch.stages <- (name, previous +. seconds) :: List.remove_assoc name watch.stages

let stage watch ?(input = false) name action =
  let started = watch.now () in
  if input then watch.input <- true;
  match action () with
  | value -> record watch name (watch.now () -. started); value
  | exception error ->
      let backtrace = Printexc.get_raw_backtrace () in
      record watch name (watch.now () -. started);
      Printexc.raise_with_backtrace error backtrace

(* The stages a report names: the longest first, at most this many. *)
let named_stages = 3

let describe watch ~stopped seconds =
  let stages = List.sort (fun (_, a) (_, b) -> Float.compare b a) watch.stages
               |> List.filteri (fun index _ -> index < named_stages)
               |> List.map (fun (name, seconds) -> Printf.sprintf "%s %.1f s" name seconds) in
  let stopped = stopped -. watch.stopped_before in
  Printf.sprintf "the request loop answered nothing for %.1f s: %s%s" seconds
    (match stages with [] -> "no stage ran" | stages -> String.concat ", " stages)
    (if stopped > 0. then Printf.sprintf "; collections stopped every domain for %.1f s of it" stopped else "")

(* End the current turn at [ended], when collections had stopped the world
   for [stopped] seconds in all, reporting it if it served input and
   lasted at least the threshold. *)
let finish watch ~ended ~stopped ~input =
  let seconds = ended -. watch.started in
  if watch.input || input then (
    if seconds > watch.longest then watch.longest <- seconds;
    if seconds >= watch.threshold then (
      watch.reported <- watch.reported + 1;
      watch.report (describe watch ~stopped seconds)))

let wait watch await =
  let ended = watch.now () and stopped = watch.stopped () in
  let waiting = await () in
  let resumed = watch.now () in
  finish watch ~ended ~stopped ~input:waiting;
  watch.started <- resumed;
  watch.stopped_before <- watch.stopped ();
  watch.stages <- [];
  watch.input <- false

let reported watch = watch.reported
let longest watch = watch.longest
