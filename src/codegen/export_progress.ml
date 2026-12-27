[@@@warning "+4"]

(* Human-readable export progress; see the interface. *)

module Constants = Hashtbl.Make (struct
    type t = Graded.Kernel.term
    let equal = Graded.Kernel.term_equal
    let hash = Graded.Kernel.term_hash
  end)

(* What one typed constant has cost so far, and the time of its last
   transition. Type instances of one declaration are distinct constants. *)
type timing = {mutable state : string; mutable last : float; mutable settled : bool; mutable spent : float;
               mutable costliest : float; mutable step : string}

type t = {
  channel : out_channel;
  started : float;
  lock : Mutex.t;
  symbols : timing Constants.t;
}

let slow_seconds = 1.0

let create ?(channel = stderr) () =
  {channel; started = Unix.gettimeofday (); lock = Mutex.create (); symbols = Constants.create 1024}

let line progress text =
  Printf.fprintf progress.channel "[%8.2fs] %s\n%!" (Unix.gettimeofday () -. progress.started) text

let phase progress text = Mutex.protect progress.lock (fun () -> line progress ("== " ^ text))

let note progress text = Mutex.protect progress.lock (fun () -> line progress ("   " ^ text))

let problems = function
  | [] -> ""
  | problems -> String.concat "" (List.map (fun problem -> "\n             problem: " ^ Problem.text problem) problems)

(* One symbol's transition. A stage works on one symbol at a time on any one
   domain, so the time since the symbol's previous transition is what this
   one cost, unless that one [settled] a piece of work, such as a symbol's
   recovery: the symbol then waited, as for the rest of the program, and
   costs nothing until it is taken up again. The cost is charged to the
   symbol, and marked when slow. A repeated transition to the state the
   symbol is already in is charged but not printed. *)
let symbol ?(distinct = "") ~settled progress ~stage constant state detail found =
  Mutex.protect progress.lock (fun () ->
      let now = Unix.gettimeofday () in
      let key = stage ^ " " ^ state ^ distinct in
      let timing, step, repeated = match Constants.find_opt progress.symbols constant with
        | Some timing -> timing, (if timing.settled then 0. else now -. timing.last), timing.state = key && found = []
        | None ->
            let timing = {state = key; last = now; settled; spent = 0.; costliest = 0.; step = key} in
            Constants.replace progress.symbols constant timing; timing, 0., false in
      timing.spent <- timing.spent +. step;
      if step > timing.costliest then (timing.costliest <- step; timing.step <- key);
      timing.state <- key; timing.last <- now; timing.settled <- settled;
      if not repeated || step >= slow_seconds then
        let elapsed = if step >= 0.01 then Printf.sprintf " (%.2fs%s)" step (if step >= slow_seconds then " SLOW" else "") else "" in
        line progress (Printf.sprintf "%-10s %-17s %s%s%s%s" stage state (Symbol_reference.name constant) elapsed detail
                         (problems found)))

let plan progress (event : Plan.event) =
  let via = match event.path with
    | [] -> ""
    | path -> "\n             needed by " ^ String.concat " → " path in
  let implementation = match event.implementation with
    | None -> ""
    | Some (name, origin) -> Printf.sprintf " by implementation %s (%s)" name origin.label in
  let view = Option.fold ~none:"" ~some:(fun view -> " as view " ^ view) event.view in
  (* Planning presents a symbol between its discovery and its next state,
     and then turns to its dependencies; its final state, once they are
     known, costs it nothing. *)
  symbol ~settled:(event.state <> Discovered) progress ~stage:"plan" event.constant
    (Plan.state_name event.state) (implementation ^ view ^ via) event.problems

let recovery = function
  | Functional_lower.Compiling_patterns -> "compiling its patterns"
  | Recovering -> "recovering its equations"
  | Proving_leaf {leaf; clause} -> Printf.sprintf "proving leaf %d of clause %d" leaf clause
  | Certified -> "its equations certified"
  | Case_recovery event ->
      Printf.sprintf "case analysis by %s %s" (Symbol_reference.name event.constant)
        (match event.state with Case_started -> "started" | Case_certified -> "certified" | Case_failed -> "failed")

let functional progress (event : Functional_program.event) =
  let state = Functional_program.state_name event.state in
  let detail = Option.fold ~none:"" ~some:(fun step -> ": " ^ recovery step) event.recovery in
  let settled = Option.is_none event.recovery && (match[@warning "-4"] event.state with
      | Source_certified | Recursion_certified | Recursion_refused | Failed | Blocked -> true
      | _ -> false) in
  symbol ~distinct:detail ~settled progress ~stage:"recover" event.constant state detail event.problems

let native progress (event : Functional_native.event) =
  let state = match event.state with
    | Lowering -> "lowering" | Lowered -> "lowered" | Failed -> "failed" | Blocked -> "blocked" | Serialized -> "serialized" in
  symbol ~settled:(event.state <> Lowering) progress ~stage:"lower" event.constant state "" event.problems

let generation progress (event : Generation.event) =
  let state = match event.state with
    | Source_certified -> "source-certified" | Serialized -> "serialized" | Failed -> "failed" | Blocked -> "blocked" in
  let parent = Option.fold ~none:"" ~some:(fun parent -> " under " ^ Symbol_reference.name parent) event.parent in
  symbol ~settled:true progress ~stage:"root" event.constant state parent event.problems

let diagnostics progress found =
  Mutex.protect progress.lock (fun () ->
      line progress (Printf.sprintf "== generation stopped with %d problem%s%s" (List.length found)
                       (if List.length found = 1 then "" else "s") (problems found)))

let summary progress =
  Mutex.protect progress.lock (fun () ->
      (* Type instances of one declaration are summed under its name. *)
      let names = Hashtbl.create 1024 in
      Constants.iter (fun constant timing ->
          let name = Symbol_reference.name constant in
          let spent, instances, costliest, step = Option.value ~default:(0., 0, 0., "") (Hashtbl.find_opt names name) in
          let costliest, step = if timing.costliest > costliest then timing.costliest, timing.step else costliest, step in
          Hashtbl.replace names name (spent +. timing.spent, instances + 1, costliest, step)) progress.symbols;
      let costliest = List.sort (fun (_, (left, _, _, _)) (_, (right, _, _, _)) -> Float.compare right left)
          (Hashtbl.fold (fun name totals all -> (name, totals) :: all) names []) in
      line progress (Printf.sprintf "== %d symbols (%d declarations) in %.2fs; the costliest:"
                       (Constants.length progress.symbols) (Hashtbl.length names) (Unix.gettimeofday () -. progress.started));
      List.iteri (fun index (name, (spent, instances, costliest, step)) ->
          if index < 20 && spent >= 0.01 then
            line progress (Printf.sprintf "   %8.2fs  %s%s  (longest step %.2fs: %s)" spent name
                             (if instances > 1 then Printf.sprintf " at %d type instances" instances else "")
                             costliest step)) costliest)
