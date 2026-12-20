(** Cold and warm dependency-load measurements: [checking.exe [JOBS
    [WORKLOAD [ROOT [THEORY]]]]], where [WORKLOAD] is [standard], [chain],
    [ml] or [artefacts], [ROOT] the theory directory, by default the
    library's sources, and [THEORY] the theory the [artefacts] workload
    checks.  Use an external process monitor for peak resident memory. *)
open Graded

(* The build directory of the executable, [_build/default/bench], locates
   the embedded-OCaml SDK beside it and the sources of the library. *)
let build = Filename.dirname (Unix.realpath Sys.executable_name)

(* What checking a theory spent: from its check's start to its end, in
   its commands, and in their proofs. *)
type spent = { mutable theory : float; mutable commands : float; mutable proofs : float; mutable count : int }

(* A cold check of a theory's closure, split by where each theory's check
   spends its time: the proofs of its commands ({!Proof_check.prove}), the
   rest of its commands, which is elaboration, and the rest of the check,
   which is joining its imports and resolving its documentation. A theory
   image saves at most the proofs, so the other two bound the time a theory
   loaded from its image still takes. Each theory is checked on one
   domain, and every activity but the closure's arrives from that domain. *)
let split ~jobs ?backend ~read base root =
  let lock = Mutex.create () in
  let spent = Hashtbl.create 256 and open_ = Hashtbl.create 256 and elaborations = ref [] in
  let record name = match Hashtbl.find_opt spent name with
    | Some spent -> spent
    | None -> let entry = {theory = 0.; commands = 0.; proofs = 0.; count = 0} in Hashtbl.add spent name entry; entry in
  (* The previous command of each theory being checked: its start and the
     domain's proof seconds then. *)
  let close name now proofs =
    match Hashtbl.find_opt open_ name with
    | Some (index, location, started, proved) ->
        let entry = record name and elapsed = now -. started and proof = proofs -. proved in
        entry.commands <- entry.commands +. elapsed;
        entry.proofs <- entry.proofs +. proof;
        entry.count <- entry.count + 1;
        elaborations := (elapsed -. proof, name, index, location) :: !elaborations;
        Hashtbl.remove open_ name
    | None -> () in
  let starts = Hashtbl.create 256 in
  let on_activity : Theory_loader.activity -> unit = fun activity ->
    let now = Unix.gettimeofday () and proofs = Proof_check.proof_seconds () in
    Mutex.protect lock (fun () -> match activity with
      | Checking theory -> Hashtbl.replace starts (Theory_name.to_string theory) now
      | Commands (theory, index, range) ->
          let name = Theory_name.to_string theory in
          close name now proofs;
          Option.iter (fun (range : Source.range) ->
              let line = (Source.position range.source range.start).line + 1 in
              Hashtbl.replace open_ name (index, line, now, proofs)) range
      | Finished theory ->
          let name = Theory_name.to_string theory in
          close name now proofs;
          Option.iter (fun started -> (record name).theory <- now -. started) (Hashtbl.find_opt starts name)
      | Discovering _ | Closure _ | Queued _ | Checked _ | Check_failed _ | Surveying _ | Waiting _ | Acquired _ | Awaiting _
      | Warned _ -> ()) in
  Gc.full_major ();
  let start = Unix.gettimeofday () in
  let theories = match Theory_loader.check ~jobs ?backend ~on_activity (Theory_loader.create base) ~read root with
    | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)
    | Ok (_, closure) ->
        List.iter (function
            | name, Theory_loader.Passed -> ignore name
            | name, (Failed _ | Blocked _) -> failwith (Theory_name.to_string name ^ " did not check")) closure;
        List.length closure in
  let wall = Unix.gettimeofday () -. start in
  let total field = Hashtbl.fold (fun _ entry sum -> sum +. field entry) spent 0. in
  let theory = total (fun entry -> entry.theory) and commands = total (fun entry -> entry.commands)
  and proofs = total (fun entry -> entry.proofs) in
  let commands_checked = Hashtbl.fold (fun _ entry sum -> sum + entry.count) spent 0 in
  let share part = if theory > 0. then 100. *. part /. theory else 0. in
  Printf.printf "artefacts jobs=%d root=%s theories=%d commands=%d wall=%.3f\n" jobs (Theory_name.to_string root) theories
    commands_checked wall;
  Printf.printf "  theory seconds %.3f: proofs %.3f (%.1f%%), elaboration %.3f (%.1f%%), imports and documentation %.3f (%.1f%%)\n"
    theory proofs (share proofs) (commands -. proofs) (share (commands -. proofs)) (theory -. commands) (share (theory -. commands));
  Printf.printf "  slowest elaboration outside proofs:\n";
  List.sort (fun (a, _, _, _) (b, _, _, _) -> Float.compare b a) !elaborations
  |> List.filteri (fun index _ -> index < 15)
  |> List.iter (fun (seconds, name, index, line) ->
      Printf.printf "    %.3f s  %s command %d (line %d)\n" seconds name index line);
  Printf.printf "  slowest theories (seconds; of which proofs):\n";
  Hashtbl.fold (fun name entry list -> (entry.theory, entry.proofs, name) :: list) spent []
  |> List.sort (fun (a, _, _) (b, _, _) -> Float.compare b a)
  |> List.filteri (fun index _ -> index < 10)
  |> List.iter (fun (seconds, proofs, name) -> Printf.printf "    %.3f  %.3f  %s\n" seconds proofs name);
  flush stdout

let () =
  (* The tools' minor heaps, the main domain's and the spawned domains', so
     the bench measures what they run with; see Runtime_options.tune_runtime. *)
  Gc.set {(Gc.get ()) with minor_heap_size = 8 * 1024 * 1024};
  Domain_budget.set_minor_heap (2 * 1024 * 1024);
  let jobs = if Array.length Sys.argv > 1 then int_of_string Sys.argv.(1) else 1 in
  let workload = if Array.length Sys.argv > 2 then Sys.argv.(2) else "standard" in
  let library = if Array.length Sys.argv > 3 then Sys.argv.(3)
    else List.fold_left Filename.concat build [Filename.parent_dir_name; Filename.parent_dir_name; Filename.parent_dir_name; "src"; "mathematics"] in
  let base = Foundation.create (Bootstrap.create ()) in
  let files = Hashtbl.create 32 in
  let add name imports body =
    let text = Printf.sprintf "theory %s where\n\n%s\n\n%s\n" name
        (String.concat "\n" (List.map (fun name -> "import " ^ name) imports)) body in
    Hashtbl.add files name (Source.make ~uri:("memory:///" ^ name ^ ".grd") ~version:0 text) in
  let config = Graded_host.Ml_compile.development ~directory:(Unix.realpath (Filename.concat build "../src")) () in
  let root, backend = match workload with
    | "standard" -> "Standard", Some (Graded_host.Ml_document.backend config)
    | "chain" ->
        for index = 0 to 31 do
          add ("Chain" ^ string_of_int index)
            (if index = 0 then [] else ["Chain" ^ string_of_int (index - 1)])
            "lemma identity: shows p ⇒ p by (intro; assumption)"
        done;
        "Chain31", None
    | "ml" ->
        let names = List.init 8 (fun index -> "Branch" ^ string_of_int index) in
        List.iter (fun name -> add name [] {|ML Tool : { val assumption : Extension.method_ } = {
          let assumption _ goal = snd (List.hd goal.Extension.assumptions)
        }
        method supplied = Tool.assumption
        lemma identity: shows p ⇒ p by (intro; supplied)|}) names;
        add "Root" names "";
        "Root", Some (Graded_host.Ml_document.backend config)
    | "artefacts" -> "", Some (Graded_host.Ml_document.backend config)
    | _ -> invalid_arg "workload must be standard, chain, ml or artefacts" in
  let theory = if Array.length Sys.argv > 4 then Sys.argv.(4) else "Algebra.BigOperators.BigOperators" in
  let root = if workload = "artefacts" then theory else root in
  let workspace = Graded_editor.Workspace.create library in
  let read name = match Hashtbl.find_opt files (Theory_name.to_string name) with
    | Some source -> Ok source | None -> Graded_editor.Workspace.read workspace name in
  let measure phase cache =
    Gc.full_major ();
    let start = Unix.gettimeofday () in
    let cache, _ = match Theory_loader.load ~jobs ?backend cache ~read (Theory_name.of_string root) with
      | Ok result -> result | Error diagnostic -> failwith (Diagnostic.to_string diagnostic) in
    Printf.printf "%s jobs=%d %s seconds=%.6f theories=%d minor_collections=%d\n%!" workload jobs phase
      (Unix.gettimeofday () -. start) (List.length (Theory_loader.entries cache) - 1) (Gc.quick_stat ()).minor_collections;
    cache in
  if workload = "artefacts" then split ~jobs ?backend ~read base (Theory_name.of_string root)
  else begin
    let cache = measure "cold" (Theory_loader.create base) in
    ignore (measure "warm" cache)
  end
