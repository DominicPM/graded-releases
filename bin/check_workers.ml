open Graded
module Json = Graded_wire.Json

type event = Checking | Checked

type summary = {
  units : int;
  current : int;
  workers_started : int;
  ended : int;
  lost : int;
  skipped : int;
  most_at_once : int;
  peak_combined : int;
  budget : int;
  held_for_memory : int;
  estimates : (int * int) list;
  reported : Theory_name.t -> bool;
}

let protocol = 1
let mebibyte = 1024 * 1024
let key = Theory_name.to_string

(* {2 The closure} *)

(* A theory of the closure: its direct imports, by index, all smaller than
   its own, the size of its source and the library owning it. *)
type node = { name : Theory_name.t; imports : int list; bytes : int; library : string }

(* The closure of [roots] as their headers name it, in topological order:
   each theory after every theory it imports, with the prelude imported as
   the loader imports it ({!Theory_loader}). A theory that cannot be read or
   parsed, or an import that closes a cycle, is left for the final check to
   report. *)
let discover ~read ~owner roots =
  let index = Hashtbl.create 1024 and visiting = Hashtbl.create 1024 and nodes = ref [] and count = ref 0 in
  let prelude = Result.is_ok (read Namespace.prelude) in
  let rec visit name =
    match Hashtbl.find_opt index (key name) with
    | Some found -> Some found
    | None when Hashtbl.mem visiting (key name) -> None
    | None ->
        Hashtbl.add visiting (key name) ();
        let bytes, names = match read name with
          | Error _ -> 0, []
          | Ok source ->
              String.length (Source.text source),
              (match Theory_syntax.parse_header source with
               | None -> []
               | Some document ->
                   let explicit = List.map (fun (import : Theory_syntax.import) -> import.path) document.imports in
                   if not prelude || Namespace.in_prelude name
                      || List.exists (fun path -> key path = key Namespace.prelude) explicit then explicit
                   else Namespace.prelude :: explicit) in
        let imports = List.sort_uniq compare (List.filter_map visit names) in
        let found = !count in
        incr count;
        Hashtbl.add index (key name) found;
        nodes := {name; imports; bytes; library = owner name} :: !nodes;
        Some found in
  List.iter (fun root -> ignore (visit root)) roots;
  Array.of_list (List.rev !nodes)

(* {2 Units}

   Units are formed as workers come free, from the theories ready then:
   every theory of a unit imports only theories already checked or in the
   unit, so units never wait for one another once started. *)

type mark = Pending | Claimed | Passed | Bad

type state = Running | Done | Failed | Lost

type unit_ = {
  id : int;
  theories : int list;  (** In topological order. *)
  estimate : int;
  closure_bytes : int * int;  (** Image bytes, and source bytes without an image, over its closure. *)
  mutable state : state;
  mutable footprint : int;
  mutable peak : int;
  mutable pid : int option;
  started_at : float;
}

(* {2 Memory} *)

(* A worker's memory before it reads a theory, and the bytes of memory
   each byte of an image, or else of a source, of the unit's closure costs
   at the worker's peak: fitted to the 30 units of cold checks of the
   calibrated synthetic library at 4,000 and 16,000 theories with four
   workers of one place each (bench/synthetic.ml, docs/contributing.md),
   where no estimate fell short of its unit's peak by more than 10% and they
   exceeded the peaks by 25% on average. *)
let process_bytes = 220 * mebibyte
let per_image_byte = 10.0
let per_source_byte = 150.0

let default_budget () =
  let physical = Graded_host.Process_memory.physical_bytes () and available = Graded_host.Process_memory.available_bytes () in
  let share = if physical > 0 then physical / 5 * 3 else 4096 * mebibyte in
  if available > 0 then min share (available / 5 * 4) else share

let margin budget = max (256 * mebibyte) (budget / 16)

(* {2 The coordinator} *)

type message = Message of int * Json.t | Ended of int * string

let live = ref [] and live_lock = Mutex.create ()

(* Kill every worker still running, with its process group. *)
let kill_live () =
  List.iter (fun pid -> try Graded_host.Process_group.kill pid with Unix.Unix_error _ -> ())
    (Mutex.protect live_lock (fun () -> let pids = !live in live := []; pids))

let () = at_exit kill_live

let object_ fields = Json.Object fields
let names list = Json.Array (List.map (fun name -> Json.String (key name)) list)
let string_member field message = match Json.member_opt field message with Some (Json.String text) -> Some text | _ -> None
let int_member field message = match Json.member_opt field message with
  | Some (Json.Number _ as number) -> (try Json.as_integer number with _ -> 0) | _ -> 0
let strings field message = match Json.member_opt field message with
  | Some (Json.Array items) -> List.filter_map (function Json.String text -> Some text | _ -> None) items
  | _ -> []

(* The options a worker is started with: the command's own, less those
   only a check or the coordinator takes, with the worker's places. *)
let worker_arguments ~jobs ~fork_proofs ~coordinator_only (options : Runtime_options.t) =
  "worker" :: List.concat_map (fun (option, value) ->
      if option = "--jobs" || List.mem option coordinator_only then []
      else option :: Option.to_list value) options.passed
  @ ["--jobs"; string_of_int jobs] @ (if fork_proofs then ["--fork-proofs"] else [])

let coordinator_only = ["--workers"; "--worker-memory"; "--format"; "--locked"; "--require-documentation"; "--fork-proofs";
                        "--trace"; "--profile"; "--lemma"; "--lemma-basename"; "--at"; "--trace-json"; "--trace-nodes";
                        "--live"; "--timeout"]

let coordinate ~workers ~budget ~jobs ~fork_proofs (options : Runtime_options.t) (setup : Runtime_options.setup) roots ~print =
  let budget = match budget with Some budget -> budget | None -> default_budget () in
  let margin = margin budget in
  let owner = match setup.libraries with
    | Some libraries -> (fun name -> match Graded_editor.Library.owner libraries name with
        | Some manifest -> manifest.name | None -> "")
    | None -> (fun _ -> "") in
  let nodes = discover ~read:setup.read ~owner roots in
  let count = Array.length nodes in
  (* The named theories that no theory of the closure imports stay with the
     check after the workers. A named theory that another imports, such as
     the prelude or a subject's umbrella, is checked by the workers like any
     other, since everything above it waits for it. *)
  let imported = Array.make count false in
  Array.iter (fun node -> List.iter (fun import -> imported.(import) <- true) node.imports) nodes;
  let excluded = Array.mapi (fun index node ->
      not imported.(index) && List.exists (fun root -> key root = key node.name) roots) nodes in
  let recorded = Runtime_options.recorded setup in
  let weight = Array.map (fun node ->
      match Option.bind recorded (fun recorded -> recorded node.name) with
      | Some seconds -> Float.max seconds 0.001
      | None -> Float.max (float_of_int node.bytes /. 20_000.) 0.001) nodes in
  let dependants = Array.make count [] in
  Array.iteri (fun index node -> List.iter (fun import -> dependants.(import) <- index :: dependants.(import)) node.imports) nodes;
  (* The heaviest chain of theories importing each, itself included. *)
  let rank = Array.make count 0. in
  for index = count - 1 downto 0 do
    rank.(index) <- weight.(index) +. List.fold_left (fun heaviest other -> Float.max heaviest rank.(other)) 0. dependants.(index)
  done;
  let total = ref 0. and library_weight = Hashtbl.create 8 and library_theories = Hashtbl.create 8 in
  Array.iteri (fun index node -> if not excluded.(index) then begin
      total := !total +. weight.(index);
      Hashtbl.replace library_weight node.library (weight.(index) +. Option.value ~default:0. (Hashtbl.find_opt library_weight node.library));
      Hashtbl.replace library_theories node.library (index :: Option.value ~default:[] (Hashtbl.find_opt library_theories node.library))
    end) nodes;
  let cap = !total /. float_of_int (2 * workers) in
  let whole library = Hashtbl.find library_weight library <= cap in
  let base = Theory.name setup.base in
  let image_bytes = Hashtbl.create 1024 in
  (* The size of the latest image of a theory's source, if the store has one. *)
  let image index =
    match Hashtbl.find_opt image_bytes index with
    | Some found -> found
    | None ->
        let node = nodes.(index) in
        let found = match setup.theory_images with
          | None -> None
          | Some images -> Result.fold ~error:(fun _ -> None) ~ok:(Theory_image.recorded_bytes images ~base node.name) (setup.read node.name) in
        if Option.is_some found then Hashtbl.add image_bytes index found;
        found in
  let marks = Array.make count Pending in
  (* A theory with an image of its source, all of whose imports are such, is
     current: the check after the workers installs it, and checks again
     whatever proves stale. *)
  let current = ref 0 in
  Array.iteri (fun index node ->
      if not excluded.(index) && List.for_all (fun import -> marks.(import) = Passed) node.imports && Option.is_some (image index)
      then (marks.(index) <- Passed; incr current)) nodes;
  let usable index = not excluded.(index) in
  let rec spoil index =
    if marks.(index) = Pending && usable index then (marks.(index) <- Bad; List.iter spoil dependants.(index)) in
  let passed index = marks.(index) = Passed in
  let ready index = usable index && marks.(index) = Pending && List.for_all passed nodes.(index).imports in
  (* The next unit: the whole of a light library once everything it imports
     from other libraries has been checked, or else theories of one library
     grown from the ready theory with the heaviest chain above it, each
     importing only theories checked or in the unit, until the unit weighs
     the cap or nothing more is ready. *)
  let form () =
    let candidates = List.filter ready (List.init count Fun.id)
                     |> List.sort (fun a b -> compare rank.(b) rank.(a)) in
    (* A light library's theories not yet checked, once none is claimed or
       spoilt and all they import from other libraries has been checked. *)
    let library_ready library =
      let theories = List.filter (fun index -> not (passed index)) (Hashtbl.find library_theories library) in
      if theories <> [] && List.for_all (fun index ->
          marks.(index) = Pending
          && List.for_all (fun import -> passed import || nodes.(import).library = library) nodes.(index).imports)
          theories
      then Some theories else None in
    let rec choose = function
      | [] -> None
      | seed :: rest ->
          let library = nodes.(seed).library in
          if whole library then
            (match library_ready library with
             | Some theories -> Some (List.sort compare theories)
             | None -> choose rest)
          else begin
            let inside = Hashtbl.create 64 and weight_in = ref 0. and taken = ref [] in
            let fits index = usable index && marks.(index) = Pending && not (Hashtbl.mem inside index)
                             && nodes.(index).library = library
                             && List.for_all (fun import -> passed import || Hashtbl.mem inside import) nodes.(index).imports in
            let seeds = ref (List.filter (fun index -> nodes.(index).library = library) (seed :: rest)) in
            let frontier = ref [] in
            let rec grow () =
              if !weight_in < cap then
                match List.filter fits !frontier |> List.sort (fun a b -> compare rank.(b) rank.(a)) with
                | best :: others ->
                    frontier := others;
                    Hashtbl.add inside best ();
                    taken := best :: !taken;
                    weight_in := !weight_in +. weight.(best);
                    frontier := List.filter fits dependants.(best) @ !frontier;
                    grow ()
                | [] -> (
                    match List.filter fits !seeds with
                    | next :: _ -> frontier := [next]; seeds := List.filter (( <> ) next) !seeds; grow ()
                    | [] -> ()) in
            grow ();
            Some (List.sort compare !taken)
          end in
    choose candidates in
  let closure theories =
    let seen = Hashtbl.create 256 in
    let rec walk index = if not (Hashtbl.mem seen index) then (Hashtbl.add seen index (); List.iter walk nodes.(index).imports) in
    List.iter walk theories;
    seen in
  (* What a unit's worker is expected to take at its peak. *)
  let estimate theories =
    let seen = closure theories in
    let images, sources = Hashtbl.fold (fun index () (images, sources) -> match image index with
        | Some bytes -> images + bytes, sources
        | None -> images, sources + nodes.(index).bytes) seen (0, 0) in
    process_bytes + int_of_float (float_of_int images *. per_image_byte +. float_of_int sources *. per_source_byte), (images, sources) in
  let theory_total = Array.fold_left (fun total excluded -> if excluded then total else total + 1) 0 excluded in
  Printf.eprintf "graded_cli: %d theories of the closure for %d workers, %d current\n%!" theory_total workers !current;
  let began = Unix.gettimeofday () and tracing_units = Sys.getenv_opt "GRADED_WORKER_ESTIMATES" = Some "1" in
  let units = Dynarray.create () in
  let events = Queue.create () and events_lock = Mutex.create () in
  let push message = Mutex.protect events_lock (fun () -> Queue.push message events) in
  let arguments = worker_arguments ~jobs ~fork_proofs ~coordinator_only options in
  let threads = ref [] and most = ref 0 and peak_combined = ref 0 and held = ref 0 and skipped = ref 0 in
  let reported = Hashtbl.create 1024 in
  let start theories (estimate, closure_bytes) =
    let unit_ = {id = Dynarray.length units; theories; estimate; closure_bytes; state = Running; footprint = 0; peak = 0;
                 pid = None; started_at = Unix.gettimeofday ()} in
    Dynarray.add_last units unit_;
    List.iter (fun index -> marks.(index) <- Claimed) theories;
    let check = object_ ["type", Json.String "check"; "unit", Json.integer unit_.id;
                         "theories", names (List.map (fun index -> nodes.(index).name) theories)] in
    threads := Thread.create (fun () ->
        match Graded_host.Worker_process.start ~program:Sys.executable_name ~arguments with
        | exception Graded_host.Worker_process.Error reason -> push (Ended (unit_.id, reason))
        | process ->
            let send message = Graded_host.Worker_process.send ~deadline:(Deadline.after 60.) process message in
            let outcome =
              try
                send check;
                let rec loop () =
                  let message = Graded_host.Worker_process.receive ~deadline:Deadline.never process in
                  push (Message (unit_.id, message));
                  if string_member "type" message = Some "done" then send (object_ ["type", Json.String "exit"]);
                  loop () in
                loop ()
              with Graded_host.Worker_process.Error reason -> reason in
            Graded_host.Worker_process.close ~grace:5. process;
            push (Ended (unit_.id, outcome))) () :: !threads in
  let running () = Dynarray.fold_left (fun count unit_ -> if unit_.state = Running then count + 1 else count) 0 units in
  let handle = function
    | Message (id, message) ->
        let unit_ = Dynarray.get units id in
        (match string_member "type" message with
         | Some "hello" ->
             let pid = int_member "pid" message in
             if pid > 0 then (unit_.pid <- Some pid; Mutex.protect live_lock (fun () -> live := pid :: !live));
             if string_member "build" message <> Some Graded_build.Build_identity.digest
             || string_member "kernel" message <> Some Trusted_identity.digest || int_member "protocol" message <> protocol then
               Option.iter (fun pid -> try Graded_host.Process_group.kill pid with Unix.Unix_error _ -> ()) unit_.pid
         | Some "memory" ->
             unit_.footprint <- int_member "footprint" message;
             unit_.peak <- max unit_.peak (int_member "peak" message)
         | Some "progress" ->
             Option.iter (fun theory ->
                 let name = Theory_name.of_string theory in
                 match string_member "event" message with
                 | Some "checking" -> print Checking name
                 | Some "checked" -> Hashtbl.replace reported theory (); print Checked name
                 | _ -> ()) (string_member "theory" message)
         | Some "done" when unit_.state = Running ->
             unit_.peak <- max unit_.peak (int_member "peak" message);
             let checked = strings "checked" message in
             let all = ref true in
             List.iter (fun index ->
                 if List.mem (key nodes.(index).name) checked then marks.(index) <- Passed
                 else (all := false; marks.(index) <- Pending; spoil index)) unit_.theories;
             unit_.state <- if !all then Done else Failed;
             if tracing_units then
               Printf.eprintf "graded_cli: unit %d of %d theories started at %.1f s, done after %.1f s (its check %d s), \
                               estimate %d MiB (images %d KiB, sources %d KiB), peak %d MiB\n%!"
                 id (List.length unit_.theories) (unit_.started_at -. began) (Unix.gettimeofday () -. unit_.started_at)
                 (int_member "seconds" message) (unit_.estimate / mebibyte) (fst unit_.closure_bytes / 1024)
                 (snd unit_.closure_bytes / 1024) (unit_.peak / mebibyte)
         | _ -> ())
    | Ended (id, reason) ->
        let unit_ = Dynarray.get units id in
        Option.iter (fun pid -> Mutex.protect live_lock (fun () -> live := List.filter (( <> ) pid) !live)) unit_.pid;
        unit_.pid <- None;
        if unit_.state = Running then begin
          unit_.state <- Lost;
          List.iter (fun index -> marks.(index) <- Pending; spoil index) unit_.theories;
          Printf.eprintf "graded_cli: a worker ended without checking unit %d; its theories are checked in this process: %s\n%!"
            id (String.trim reason)
        end in
  let pressure_said = ref false and held_now = ref false in
  let rec schedule () =
    List.iter handle (Mutex.protect events_lock (fun () -> let taken = List.of_seq (Queue.to_seq events) in Queue.clear events; taken));
    let combined = Dynarray.fold_left (fun total unit_ -> if unit_.state = Running then total + unit_.footprint else total) 0 units in
    peak_combined := max !peak_combined combined;
    let available = Graded_host.Process_memory.available_bytes () in
    let pressured = running () > 0 && available > 0 && available < margin in
    if pressured && not !pressure_said then (
      pressure_said := true;
      Printf.eprintf "graded_cli: the host has %d MiB available, less than the %d MiB margin: no new unit starts until it has more\n%!"
        (available / mebibyte) (margin / mebibyte))
    else if not pressured then pressure_said := false;
    let rec admit () =
      let busy = running () in
      if not pressured && busy < workers then
        match form () with
        | None -> ()
        | Some theories ->
            let (needed, _) as estimated = estimate theories in
            let used = Dynarray.fold_left (fun total unit_ ->
                if unit_.state = Running then total + max unit_.estimate unit_.footprint else total) 0 units in
            if busy = 0 || (used + needed + margin <= budget && (available = 0 || available >= needed + margin)) then (
              held_now := false;
              start theories estimated;
              most := max !most (busy + 1);
              admit ())
            else if not !held_now then (held_now := true; incr held) in
    admit ();
    if running () > 0 then (Thread.delay 0.05; schedule ()) in
  (* An interrupted or terminated check takes its workers with it. *)
  let ending status = Sys.Signal_handle (fun _ -> kill_live (); exit status) in
  let previous = List.map (fun (signal, status) -> signal, Sys.signal signal (ending status))
      [Sys.sigint, 130; Sys.sigterm, 143; Sys.sighup, 129] in
  Fun.protect ~finally:(fun () ->
      kill_live (); List.iter Thread.join !threads;
      List.iter (fun (signal, handler) -> Sys.set_signal signal handler) previous) schedule;
  (* Messages that arrived as the last workers ended. *)
  List.iter handle (List.of_seq (Queue.to_seq events));
  Array.iteri (fun index mark -> if usable index && mark = Bad then incr skipped) marks;
  let count state = Dynarray.fold_left (fun total unit_ -> if unit_.state = state then total + 1 else total) 0 units in
  {units = Dynarray.length units; current = !current; workers_started = Dynarray.length units;
   ended = count Done + count Failed; lost = count Lost; skipped = !skipped; most_at_once = !most;
   peak_combined = !peak_combined; budget; held_for_memory = !held;
   estimates = Dynarray.to_list units |> List.filter_map (fun unit_ -> match unit_.state with
       | (Done | Failed) when unit_.peak > 0 -> Some (unit_.estimate, unit_.peak)
       | _ -> None);
   reported = (fun name -> Hashtbl.mem reported (key name))}

let report summary =
  let worst = List.fold_left (fun worst (estimate, peak) ->
      Float.max worst (float_of_int (peak - estimate) /. float_of_int peak *. 100.)) neg_infinity summary.estimates in
  Printf.eprintf "graded_cli: workers checked %d of %d units (at most %d at once, %d held for memory, %d lost, %d theories skipped, \
                  %d current); combined footprint at most %d MiB under a budget of %d MiB%s\n%!"
    summary.ended summary.units summary.most_at_once summary.held_for_memory summary.lost summary.skipped
    summary.current (summary.peak_combined / mebibyte) (summary.budget / mebibyte)
    (if summary.estimates = [] then ""
     else if worst > 0. then Printf.sprintf "; an estimate was %.0f%% below its unit's peak" worst
     else Printf.sprintf "; every estimate covered its unit's peak, the closest by %.0f%%" (-. worst))

(* {2 The worker} *)

let serve ~fork_proofs (options : Runtime_options.t) =
  let connection = Graded_worker.Connection.stdio () in
  let lock = Mutex.create () in
  let send message = Mutex.protect lock (fun () -> Graded_worker.Connection.send connection message) in
  send (object_ ["type", Json.String "hello"; "protocol", Json.integer protocol;
                 "build", Json.String Graded_build.Build_identity.digest; "kernel", Json.String Trusted_identity.digest;
                 "pid", Json.integer (Unix.getpid ())]);
  let setup = Runtime_options.setup options in
  let request = Graded_worker.Connection.receive connection in
  if string_member "type" request <> Some "check" then 2 else begin
    let unit_id = int_member "unit" request in
    let requested = List.map Theory_name.of_string (strings "theories" request) in
    (* Fault injection for the tests: a worker given this theory dies at once. *)
    (match Sys.getenv_opt "GRADED_TEST_WORKER_CRASH" with
     | Some theory when List.mem theory (strings "theories" request) -> Unix._exit 70
     | Some _ | None -> ());
    let started = Unix.gettimeofday () in
    let progress = Queue.create () and progress_lock = Mutex.create () in
    let flush_progress () =
      List.iter send (Mutex.protect progress_lock (fun () ->
          let taken = List.of_seq (Queue.to_seq progress) in Queue.clear progress; taken)) in
    let memory () = object_ ["type", Json.String "memory";
                             "footprint", Json.integer (Graded_host.Process_memory.footprint_bytes ());
                             "peak", Json.integer (Graded_host.Process_memory.peak_footprint_bytes ())] in
    let running = Atomic.make true in
    (* Memory and progress go to the coordinator from this domain, five
       times a second, memory every half second. *)
    let ticker = Thread.create (fun () ->
        let ticks = ref 0 in
        while Atomic.get running do
          Thread.delay 0.1;
          flush_progress ();
          incr ticks;
          if !ticks mod 5 = 0 then send (memory ())
        done) () in
    let name, read, admit = Runtime_options.roots ?admit:setup.admit setup.read requested in
    let note event theory =
      (* Only the unit's own theories: the imports it installs are other units'. *)
      if List.exists (fun requested -> key requested = key theory) requested then
        Mutex.protect progress_lock (fun () ->
            Queue.push (object_ ["type", Json.String "progress"; "theory", Json.String (key theory); "event", Json.String event])
              progress) in
    let on_activity : Theory_loader.activity -> unit = function
      | Checking theory -> note "checking" theory
      | Checked theory -> note "checked" theory
      | Check_failed theory -> note "failed" theory
      | _ -> () in
    let outcome =
      Fun.protect ~finally:(fun () -> Atomic.set running false; Thread.join ticker) (fun () ->
          (* The theory that imports a unit's theories is no theory of the
             closure, and a check in one process writes no image of it. *)
          let verifier = Option.map (fun verifier (input : Theory_loader.verification_input) ->
              if key input.verification_document.name = key name then None else verifier input)
              (Runtime_options.verifier setup) in
          let loader = Theory_loader.create ?verifier ?recorded:(Runtime_options.recorded setup)
              ?admit ?vouched:(Runtime_options.vouched setup) setup.base in
          Theory_loader.check ~jobs:options.jobs ~backend:(setup.backend ()) ~on_activity ~release:Theory_loader.Documents
            ~fork_proofs loader ~read name) in
    (* The images go into the store before the unit is reported done. *)
    Runtime_options.report_artefacts setup;
    flush_progress ();
    let checked, failed = match outcome with
      | Error _ -> [], []
      | Ok (_, closure) ->
          List.filter_map (fun (theory, status) -> match status with Theory_loader.Passed -> Some theory | _ -> None) closure,
          List.filter_map (fun (theory, status) -> match status with Theory_loader.Failed _ -> Some theory | _ -> None) closure in
    send (object_ ["type", Json.String "done"; "unit", Json.integer unit_id; "checked", names checked; "failed", names failed;
                   "seconds", Json.integer (int_of_float (Unix.gettimeofday () -. started));
                   "peak", Json.integer (Graded_host.Process_memory.peak_footprint_bytes ())]);
    (match Graded_worker.Connection.receive connection with
     | _ -> ()
     | exception _ -> ());
    0
  end
