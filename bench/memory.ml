(** What a dependency load and its documentation retain:
    [memory.exe [JOBS [ROOT [THEORY [PHASE]]]]] loads [THEORY] (default a
    small closure) from the sources beneath [ROOT] with [JOBS] checking
    domains and reports the process footprint and OCaml heap, then how much
    of the loaded entries each kind of retained value holds. [PHASE] is
    [load] (the default), [presentation], which projects and retains only
    the first publication representation, or [html], which additionally
    writes the raw site without invoking TeX or MathJax and reports before
    and after collection.
    Timings and sizes are observations, not test gates; use an external
    process monitor for the peak footprint. *)
open Graded

let build = Filename.dirname (Unix.realpath Sys.executable_name)

let mib words = float_of_int words *. 8. /. 1048576.

let bytes_mib bytes = float_of_int bytes /. 1048576.

let report label =
  let stat = Gc.quick_stat () in
  Printf.printf
    "%-28s footprint=%7.0f MiB heap=%7.0f MiB top_heap=%7.0f MiB live=%7.0f MiB major_collections=%d\n%!"
    label (bytes_mib (Graded_host.Process_memory.footprint_bytes ()))
    (mib stat.heap_words) (mib stat.top_heap_words) (mib stat.live_words) stat.major_collections

let () =
  Gc.set {(Gc.get ()) with minor_heap_size = 8 * 1024 * 1024};
  Domain_budget.set_minor_heap (2 * 1024 * 1024);
  let argument i default = if Array.length Sys.argv > i && Sys.argv.(i) <> "" then Sys.argv.(i) else default in
  let jobs = int_of_string (argument 1 "4") in
  let library = argument 2 (List.fold_left Filename.concat build
      [Filename.parent_dir_name; Filename.parent_dir_name; Filename.parent_dir_name; "src"; "mathematics"]) in
  let root = argument 3 "Algebra.Group.PrimeTI.Hypothesis" in
  let phase = argument 4 "load" in
  if not (List.mem phase ["load"; "presentation"; "html"]) then
    invalid_arg "PHASE must be load, presentation or html";
  let config = Graded_host.Ml_compile.development ~directory:(Unix.realpath (Filename.concat build "../src")) () in
  let backend = Graded_host.Ml_document.backend config in
  let workspace = Graded_editor.Workspace.create library in
  let read name = Graded_editor.Workspace.read workspace name in
  let base = Foundation.create (Bootstrap.create ()) in
  report "start";
  let start = Unix.gettimeofday () in
  let cache, _ = match Theory_loader.load ~jobs ~backend (Theory_loader.create base) ~read (Theory_name.of_string root) with
    | Ok result -> result | Error diagnostic -> failwith (Diagnostic.to_string diagnostic) in
  Printf.printf "loaded %d theories in %.1fs\n%!" (List.length (Theory_loader.entries cache) - 1) (Unix.gettimeofday () -. start);
  report "after load";
  Gc.full_major ();
  report "after full_major";
  Gc.compact ();
  report "after compact";
  let entries = List.map snd (Theory_loader.entries cache) in
  let live = (Gc.stat ()).live_words in
  Printf.printf "live=%.0f MiB\n%!" (mib live);
  let size name value = Printf.printf "%-34s %8.1f MiB\n%!" name (mib (Obj.reachable_words (Obj.repr value))) in
  size "all entries" entries;
  let checked = List.filter_map (fun (entry : Theory_loader.entry) -> Theory_loader.checked entry) entries in
  let results = List.concat_map (fun (checked : Theory_document.checked) -> checked.results) checked in
  Printf.printf "commands=%d\n" (List.length results);
  size "theories (final)" (List.map (fun (entry : Theory_loader.entry) -> entry.theory) entries);
  size "results" results;
  size "results.theory" (List.map (fun (r : Theory_document.result) -> r.theory) results);
  size "results.proof (as kept)" (List.map (fun (r : Theory_document.result) -> Obj.repr r.proof) results);
  size "results.theorem" (List.map (fun (r : Theory_document.result) -> r.theorem) results);
  size "results.occurrences" (List.map (fun (r : Theory_document.result) -> r.occurrences) results);
  size "checked.document" (List.map (fun (c : Theory_document.checked) -> c.document) checked);
  size "checked.initial" (List.map (fun (c : Theory_document.checked) -> c.initial) checked);
  size "checked.theory" (List.map (fun (c : Theory_document.checked) -> c.theory) checked);
  size "dependencies" (List.map (fun (entry : Theory_loader.entry) -> entry.dependencies) entries);
  (* What the requested theory's entry holds in observations, forced or not. *)
  (match List.rev (Theory_loader.entries cache) with
   | (_, root) :: _ ->
       let results = (Option.get (Theory_loader.checked root)).results in
       size "root entry" root;
       size "root observations (as kept)" (List.map (fun (r : Theory_document.result) -> Obj.repr r.proof) results)
   | [] -> ());
  if phase = "presentation" then begin
    let presentations = List.filter_map (fun (name, (entry : Theory_loader.entry)) ->
        Option.map (fun checked -> name, Theory_document.presentation_of_checked checked) (Theory_loader.checked entry))
        (Theory_loader.entries cache) in
    let projected = List.map snd presentations in
    let results = List.concat_map (fun (theory : Theory_document.Presentation.t) -> theory.results) projected in
    Printf.printf "presentation theories=%d commands=%d\n%!" (List.length projected) (List.length results);
    size "presentations" projected;
    size "presentation.document" (List.map (fun (theory : Theory_document.Presentation.t) -> theory.document) projected);
    size "presentation.theory" (List.map (fun (theory : Theory_document.Presentation.t) -> theory.theory) projected);
    size "presentation.results" results;
    size "presentation.theorem" (List.map (fun (result : Theory_document.Presentation.result) -> result.theorem) results);
    size "presentation.occurrences" (List.map (fun (result : Theory_document.Presentation.result) -> result.occurrences) results);
    size "presentation.documented" (List.map (fun (result : Theory_document.Presentation.result) -> result.documented) results);
    Gc.full_major ();
    report "presentation full_major";
    Gc.compact ();
    report "presentation compact";
    ignore presentations
  end else if phase = "html" then begin
    let theories = List.filter_map (fun (name, (entry : Theory_loader.entry)) ->
        Option.map (fun checked -> name, Theory_document.presentation_of_checked checked) (Theory_loader.checked entry))
        (Theory_loader.entries cache) in
    let output = Filename.temp_file "graded-memory-site-" "" in
    Sys.remove output;
    Fun.protect ~finally:(fun () -> if Graded_host.File_tree.exists output then
        Graded_host.File_tree.remove output) (fun () ->
      Gc.compact ();
      report "before raw html";
      let started = Unix.gettimeofday () in
      let rendered = Site_fixture.write ~jobs ~asset_root:(fun _ -> Some library) ~base
          ~output ~roots:[Theory_name.of_string root] theories in
      Printf.printf "rendered pages=%d declarations=%d seconds=%.1f\n%!"
        rendered.pages rendered.declarations (Unix.gettimeofday () -. started);
      report "after raw html";
      Gc.full_major ();
      report "html full_major";
      Gc.compact ();
      report "html compact")
  end
