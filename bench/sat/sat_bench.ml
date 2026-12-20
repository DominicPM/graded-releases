(** SAT benchmarks of the generated solver, alone or through kernel replay. *)
module Json = Graded_wire.Json

type options = {
  timing : Bench_timing.t;
  jobs : int;
  fuel : int;
  limit : int option;
  replay : bool;
  reference : string option;
  statuses : string option;
  output : string option;
  summary : string option;
  label : string;
}

let number value = Json.Number (Printf.sprintf "%.6g" value)

let replay_fields = function
  | Sat_pipeline.Accepted {grade; hypotheses; seconds} ->
      ["seconds", number seconds; "accepted", Json.Bool true; "grade", Json.String grade;
       "hypotheses", Json.integer hypotheses]
  | Sat_pipeline.Refused {reason; seconds} ->
      ["seconds", number seconds; "accepted", Json.Bool false; "error", Json.String reason]
  | Sat_pipeline.Unfinished {seconds} -> ["seconds", number seconds; "timeout", Json.Bool true]

let run_fields problem (run : Sat_pipeline.run) =
  let answer = match run.answer with
    | Sat_pipeline.Model model ->
        ["answer", Json.String (if Sat_pipeline.satisfies problem model then "sat" else "wrong-model")]
    | Sat_pipeline.Refutation {steps; replay} ->
        ["answer", Json.String "unsat"; "certificate", steps] @
        (match replay with Some replay -> ["replay", Json.Object (replay_fields replay)] | None -> [])
    | Sat_pipeline.Unknown -> ["answer", Json.String "unknown"]
    | Sat_pipeline.Timeout -> ["answer", Json.String "timeout"] in
  answer @ ["seconds", number run.seconds; "ticks", Json.integer run.ticks] @
  (if run.prepare_seconds > 0. then ["prepare_seconds", number run.prepare_seconds] else [])

let peak_heap () = Json.integer ((Gc.quick_stat ()).top_heap_words * (Sys.word_size / 8))

let reference_answer options solver problem =
  let directory = Filename.temp_dir "graded-bench-" "" in
  let path = Filename.concat directory "instance.cnf" in
  Fun.protect ~finally:(fun () ->
      (try Sys.remove path with Sys_error _ -> ());
      (try Sys.rmdir directory with Sys_error _ -> ()))
    (fun () ->
       Sat_pipeline.write path problem;
       Bench_reference.run ~solver ~language:Bench_reference.Dimacs
         ~timeout:(Bench_timing.timeout options.timing) ~path)

let run_instance options (instance : Bench_corpus.instance) =
  let problem = Sat_pipeline.read instance.path in
  let clock = Bench_timing.clock options.timing in
  let deadline = clock () +. Bench_timing.timeout options.timing in
  let run = (if options.replay then Sat_pipeline.tactic else Sat_pipeline.engine)
      ~clock ~fuel:options.fuel ~deadline problem in
  let fields = run_fields problem run in
  let reference = match options.reference with
    | Some solver -> ["reference", reference_answer options solver problem]
    | None -> [] in
  let expected = match instance.expected with Some status -> ["expected", Json.String status] | None -> [] in
  Json.Object (["instance", Json.String instance.name;
                "family", Json.String instance.family;
                "variables", Json.integer problem.variables;
                "clauses", Json.integer (List.length problem.clauses)] @ expected @ fields @
               ["peak_heap_bytes", peak_heap ()] @ reference)

let replay_summary records =
  let replays = List.filter_map (fun record -> Json.member_opt "replay" record) records in
  let accepted = List.filter (fun replay -> Json.member_opt "accepted" replay = Some (Json.Bool true)) replays in
  let seconds replay = match Json.member_opt "seconds" replay with
    | Some (Json.Number value) -> float_of_string value | _ -> 0. in
  let grades = List.sort_uniq String.compare (List.filter_map (fun replay ->
      match Json.member_opt "grade" replay with Some (Json.String grade) -> Some grade | _ -> None) accepted) in
  let unfinished = List.filter (fun replay -> Json.member_opt "timeout" replay = Some (Json.Bool true)) replays in
  Json.Object ["refutations", Json.integer (List.length replays);
               "accepted", Json.integer (List.length accepted);
               "unfinished", Json.integer (List.length unfinished);
               "grades", Json.Array (List.map (fun grade -> Json.String grade) grades);
               "seconds_total", number (List.fold_left (fun total replay -> total +. seconds replay) 0. accepted);
               "seconds_max", number (List.fold_left (fun top replay -> Float.max top (seconds replay)) 0. accepted)]

let usage () =
  prerr_endline ("usage: sat_bench.exe " ^ Bench_timing.usage ^ " [--jobs N] [--fuel N] [--limit K] \
                 [--replay] [--reference z3] [--statuses FILE] [--output FILE] [--summary FILE] [--label TEXT] \
                 (MANIFEST [FAMILY ...] | --files PATH ...)");
  exit 2

let parse arguments =
  let rec go options files arguments = match Bench_timing.parse options.timing arguments with
    | Some (timing, rest) -> go {options with timing} files rest
    | None -> match arguments with
    | "--jobs" :: value :: rest -> go {options with jobs = int_of_string value} files rest
    | "--fuel" :: value :: rest -> go {options with fuel = int_of_string value} files rest
    | "--limit" :: value :: rest -> go {options with limit = Some (int_of_string value)} files rest
    | "--replay" :: rest -> go {options with replay = true} files rest
    | "--reference" :: solver :: rest ->
        if not (Bench_reference.available solver) then failwith (solver ^ " is not installed");
        go {options with reference = Some solver} files rest
    | "--statuses" :: path :: rest -> go {options with statuses = Some path} files rest
    | "--output" :: path :: rest -> go {options with output = Some path} files rest
    | "--summary" :: path :: rest -> go {options with summary = Some path} files rest
    | "--label" :: text :: rest -> go {options with label = text} files rest
    | "--files" :: rest -> options, true, rest
    | argument :: _ when String.length argument > 1 && argument.[0] = '-' -> usage ()
    | rest -> options, files, rest in
  go {timing = Bench_timing.default ~timeout:60.; jobs = 4; fuel = 1_000_000_000; limit = None;
      replay = false; reference = None; statuses = None; output = None; summary = None; label = "generated SAT"} false arguments

let () =
  let options, direct, rest = parse (List.tl (Array.to_list Sys.argv)) in
  Option.iter (fun reason -> prerr_endline ("sat_bench.exe: " ^ reason); usage ())
    (Bench_timing.conflict options.timing);
  let timeout = Bench_timing.timeout options.timing in
  let instances = match direct, rest with
    | true, paths -> Bench_corpus.of_paths ~extension:".cnf" paths
    | false, manifest :: families ->
        Bench_corpus.instances ~extension:".cnf"
          ?families:(if families = [] then None else Some families) ?limit:options.limit manifest
    | false, [] -> usage () in
  let output = match options.output with Some path -> open_out_bin path | None -> stdout in
  let records = ref [] in
  Bench_pool.run ~jobs:options.jobs ~limit:(Bench_timing.limit options.timing)
    ~task:(run_instance options) instances
    ~on_result:(fun (instance : Bench_corpus.instance) record ->
        let record = match record with
          | Json.Object fields when not (List.mem_assoc "instance" fields) ->
              Json.Object (["instance", Json.String instance.name;
                            "family", Json.String instance.family] @
                           (match instance.expected with Some status -> ["expected", Json.String status] | None -> []) @
                           ["seconds", number timeout] @ fields)
          | record -> record in
        records := record :: !records;
        output_string output (Json.encode record ^ "\n");
        flush output);
  if output != stdout then close_out output;
  let records = List.rev !records in
  let statuses = Option.map Bench_report.read_statuses options.statuses in
  let summary = match Bench_report.summary ?statuses ~label:options.label ~timeout records with
    | Json.Object fields when options.replay -> Json.Object (fields @ ["replay", replay_summary records])
    | summary -> summary in
  Option.iter (fun path -> Out_channel.with_open_bin path (fun channel ->
      output_string channel (Json.encode summary ^ "\n"))) options.summary;
  Out_channel.flush stdout;
  let saved = Unix.dup Unix.stdout in
  Unix.dup2 Unix.stderr Unix.stdout;
  Bench_report.print_table summary;
  Out_channel.flush stdout;
  Unix.dup2 saved Unix.stdout
