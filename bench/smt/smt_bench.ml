(** SMT benchmarks of the generated SMT engine on SMT-LIB scripts. *)
module Json = Graded_wire.Json

type options = {
  timing : Bench_timing.t;
  jobs : int;
  steps : int;
  eager_blasting : bool option;
  solve_equations : bool option;
  models : bool;
  per_family : int option;
  max_bytes : int option;
  reference : string option;
  statuses : string option;
  output : string option;
  summary : string option;
  label : string;
}

let number value = Json.Number (Printf.sprintf "%.6g" value)

type instance = { path : string; name : string; family : string }

(* The status a script declares, found by a textual scan, so that the
   reference solver's answer can still be judged when the front end refuses
   the script or the deadline stops it. *)
let declared_status text =
  let marker = ":status " in
  let rec find from =
    match String.index_from_opt text from ':' with
    | None -> None
    | Some position when position + String.length marker <= String.length text
                         && String.sub text position (String.length marker) = marker ->
        let start = position + String.length marker in
        let stop = ref start in
        while !stop < String.length text && (match text.[!stop] with 'a' .. 'z' -> true | _ -> false) do incr stop done;
        (match String.sub text start (!stop - start) with
         | "sat" | "unsat" as status -> Some status
         | _ -> None)
    | Some position -> find (position + 1) in
  find 0

(* A record crosses from its worker process as JSON text, which the parent
   parses under the reader's default limits of 1 MiB and 100,000 values
   ({!Json.parse}). A record whose model would exceed them, with room left
   for the processor usage the pool adds, keeps its answer and model check
   and gives the model's encoded size in place of its values. *)
let record_bytes = 1_048_576 - 65_536 and record_values = 100_000 - 1_000

let rec values = function
  | Json.Array items -> List.fold_left (fun count item -> count + values item) 1 items
  | Json.Object fields -> List.fold_left (fun count (_, value) -> count + values value) 1 fields
  | Json.Null | Json.Bool _ | Json.Number _ | Json.String _ -> 1

let fitted = function
  | Json.Object fields as record when List.mem_assoc "model" fields ->
      let fits = values record <= record_values
                 && (match Json.encoded_size ~max_bytes:record_bytes record with
                     | _ -> true | exception Json.Unencodable _ -> false) in
      if fits then record
      else
        let bytes = Json.encoded_size ~max_bytes:max_int (List.assoc "model" fields) in
        Json.Object (List.map (function
            | "model", _ -> "model", Json.Object ["omitted", Json.integer bytes]
            | field -> field) fields)
  | record -> record

let run_instance options instance =
  let text = In_channel.with_open_bin instance.path In_channel.input_all in
  let clock = Bench_timing.clock options.timing in
  let deadline = clock () +. Bench_timing.timeout options.timing in
  let run = Smt_solve.run ~clock ?eager_blasting:options.eager_blasting
      ?solve_equations:options.solve_equations ~models:options.models
      ~steps:options.steps ~deadline text in
  let expected = match run.expected with
    | Some status -> Some status
    | None -> declared_status text in
  let fields =
    (match run.logic with Some logic -> ["logic", Json.String logic] | None -> []) @
    ["answer", Json.String (Smt_solve.answer_text run.answer); "seconds", number run.seconds;
     "ticks", Json.integer run.ticks] @ run.fields in
  let reference = match options.reference with
    | Some solver -> ["reference", Bench_reference.run ~solver ~language:Bench_reference.Smtlib
                        ~timeout:(Bench_timing.timeout options.timing) ~path:instance.path]
    | None -> [] in
  fitted (Json.Object (["instance", Json.String instance.name;
                        "family", Json.String instance.family] @
                       (match expected with Some status -> ["expected", Json.String status] | None -> []) @
                       fields @ ["peak_heap_bytes", Json.integer ((Gc.quick_stat ()).top_heap_words * (Sys.word_size / 8))]
                       @ reference))

(* The family of a script: its archive and the directory below the logic. *)
let family (instance : Bench_corpus.instance) =
  let parts = String.split_on_char '/' instance.path in
  let rec after = function
    | "non-incremental" :: _logic :: family :: _ :: _ -> Some family
    | _ :: rest -> after rest
    | [] -> None in
  match after parts with
  | Some family -> instance.family ^ "/" ^ family
  | None -> instance.family

let sample count list =
  let length = List.length list in
  if length <= count then list
  else List.filteri (fun index _ -> index * count / length <> (index + 1) * count / length) list

let select options instances =
  let sized = List.filter (fun (instance : Bench_corpus.instance) -> match options.max_bytes with
      | Some limit -> (Unix.stat instance.path).st_size <= limit
      | None -> true) instances in
  let families = List.fold_left (fun families instance ->
      let name = family instance in
      if List.mem_assoc name families then
        List.map (fun (key, members) -> key, if key = name then instance :: members else members) families
      else families @ [name, [instance]]) [] sized in
  List.concat_map (fun (name, members) ->
      let members = List.rev members in
      let members = match options.per_family with Some count -> sample count members | None -> members in
      List.map (fun (instance : Bench_corpus.instance) ->
          {path = instance.path; name = instance.name; family = name}) members)
    families

let usage () =
  prerr_endline ("usage: smt_bench.exe " ^ Bench_timing.usage ^ " \
                 [--jobs N] [--steps N] [--blasting eager|lazy] [--solve-equations] [--models] \
                 [--per-family K] [--max-bytes B] [--reference z3] [--statuses FILE] [--output FILE] [--summary FILE] \
                 [--label TEXT] (MANIFEST [ARCHIVE ...] | --files PATH ...)");
  exit 2

let parse arguments =
  let rec go options arguments = match Bench_timing.parse options.timing arguments with
    | Some (timing, rest) -> go {options with timing} rest
    | None -> match arguments with
    | "--jobs" :: value :: rest -> go {options with jobs = int_of_string value} rest
    | "--steps" :: value :: rest -> go {options with steps = int_of_string value} rest
    | "--blasting" :: "eager" :: rest -> go {options with eager_blasting = Some true} rest
    | "--blasting" :: "lazy" :: rest -> go {options with eager_blasting = Some false} rest
    | "--solve-equations" :: rest -> go {options with solve_equations = Some true} rest
    | "--models" :: rest -> go {options with models = true} rest
    | "--per-family" :: value :: rest -> go {options with per_family = Some (int_of_string value)} rest
    | "--max-bytes" :: value :: rest -> go {options with max_bytes = Some (int_of_string value)} rest
    | "--reference" :: solver :: rest ->
        if not (Bench_reference.available solver) then failwith (solver ^ " is not installed");
        go {options with reference = Some solver} rest
    | "--statuses" :: path :: rest -> go {options with statuses = Some path} rest
    | "--output" :: path :: rest -> go {options with output = Some path} rest
    | "--summary" :: path :: rest -> go {options with summary = Some path} rest
    | "--label" :: text :: rest -> go {options with label = text} rest
    | "--files" :: rest -> options, true, rest
    | argument :: _ when String.length argument > 1 && argument.[0] = '-' -> usage ()
    | rest -> options, false, rest in
  go {timing = Bench_timing.default ~timeout:60.; jobs = 4; steps = 1_000_000_000;
      eager_blasting = None; solve_equations = None; models = false; per_family = None;
      max_bytes = None; reference = None; statuses = None;
      output = None; summary = None; label = "generated SMT engine"} arguments

let () =
  let options, direct, rest = parse (List.tl (Array.to_list Sys.argv)) in
  Option.iter (fun reason -> prerr_endline ("smt_bench.exe: " ^ reason); usage ())
    (Bench_timing.conflict options.timing);
  let timeout = Bench_timing.timeout options.timing in
  let instances = match direct, rest with
    | true, paths -> Bench_corpus.of_paths ~extension:".smt2" paths
    | false, manifest :: archives ->
        Bench_corpus.instances ~extension:".smt2" ?families:(if archives = [] then None else Some archives) manifest
    | false, [] -> usage () in
  let output = match options.output with Some path -> open_out_bin path | None -> stdout in
  let records = ref [] in
  Bench_pool.run ~jobs:options.jobs ~limit:(Bench_timing.limit ~audit:Smt_solve.independent_limit options.timing)
    ~task:(run_instance options) (select options instances)
    ~on_result:(fun instance record ->
        let record = match record with
          | Json.Object fields when not (List.mem_assoc "instance" fields) ->
              Json.Object (["instance", Json.String instance.name;
                            "family", Json.String instance.family; "seconds", number timeout] @ fields)
          | record -> record in
        records := record :: !records;
        output_string output (Json.encode record ^ "\n");
        flush output);
  if output != stdout then close_out output;
  let statuses = Option.map Bench_report.read_statuses options.statuses in
  let summary = Bench_report.summary ?statuses ~label:options.label ~timeout (List.rev !records) in
  Option.iter (fun path -> Out_channel.with_open_bin path (fun channel ->
      output_string channel (Json.encode summary ^ "\n"))) options.summary;
  Out_channel.flush stdout;
  let saved = Unix.dup Unix.stdout in
  Unix.dup2 Unix.stderr Unix.stdout;
  Bench_report.print_table summary;
  Out_channel.flush stdout;
  Unix.dup2 saved Unix.stdout
