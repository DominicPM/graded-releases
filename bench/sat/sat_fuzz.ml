(** Differential fuzzing of the generated SAT solver against exhaustive
    search, z3 and kernel replay. *)

type options = { seed : int; count : int; variables : int; ratio : float; defects : string }

(* A clause of one to five literals, with repetitions and complementary
   pairs allowed. *)
let random_clause random variables =
  let length = 1 + Random.State.int random 5 in
  List.init length (fun _ ->
      let variable = 1 + Random.State.int random variables in
      if Random.State.bool random then variable else - variable)

let instance options case : Sat_pipeline.problem =
  let random = Random.State.make [|options.seed; case|] in
  let variables = 1 + Random.State.int random options.variables in
  let clauses = max 1 (int_of_float (options.ratio *. float_of_int variables *. (0.5 +. Random.State.float random 1.))) in
  {variables; clauses = List.init clauses (fun _ -> random_clause random variables)}

(* Exhaustive satisfiability for at most 20 variables. *)
let exhaustive (problem : Sat_pipeline.problem) =
  let clauses = List.map Array.of_list problem.clauses |> Array.of_list in
  let rec search assignment =
    if assignment >= 1 lsl problem.variables then false
    else
      let holds literal = (assignment lsr (abs literal - 1)) land 1 = (if literal > 0 then 1 else 0) in
      if Array.for_all (Array.exists holds) clauses then true else search (assignment + 1) in
  search 0

let expected (problem : Sat_pipeline.problem) =
  if problem.variables <= 20 then Some (if exhaustive problem then "sat" else "unsat"), "exhaustive search"
  else if Bench_reference.available "z3" then begin
    let directory = Filename.temp_dir "graded-fuzz-" "" in
    let path = Filename.concat directory "instance.cnf" in
    Sat_pipeline.write path problem;
    let result = Bench_reference.run ~solver:"z3" ~language:Bench_reference.Dimacs ~timeout:60. ~path in
    Sys.remove path; Sys.rmdir directory;
    match Graded_wire.Json.member_opt "answer" result with
    | Some (Graded_wire.Json.String ("sat" | "unsat" as answer)) -> Some answer, "z3"
    | _ -> None, "z3"
  end else None, "no reference"

let report options case (problem : Sat_pipeline.problem) message =
  let path = Filename.concat options.defects (Printf.sprintf "S13-defect-sat-fuzz-%d-%d.md" options.seed case) in
  Out_channel.with_open_bin path (fun output ->
      Printf.fprintf output "# Generated SAT solver disagreement (fuzz seed %d, case %d)\n\n%s\n\n\
                             Reproduce: `bench/sat/sat_fuzz.exe --seed %d --variables %d --ratio %g` (case %d).\n\n\
                             ```\np cnf %d %d\n" options.seed case message options.seed options.variables
        options.ratio case problem.variables (List.length problem.clauses);
      List.iter (fun clause -> List.iter (Printf.fprintf output "%d ") clause; output_string output "0\n")
        problem.clauses;
      output_string output "```\n");
  Printf.printf "case %d: %s (%s)\n%!" case message path

let check options case =
  let problem = instance options case in
  let deadline = Unix.gettimeofday () +. 60. in
  let run = Sat_pipeline.tactic ~clock:Unix.gettimeofday ~fuel:1_000_000_000 ~deadline problem in
  let reference, oracle = expected problem in
  let failure = match run.answer, reference with
    | Sat_pipeline.Model model, _ when not (Sat_pipeline.satisfies problem model) -> Some "the model falsifies a clause"
    | Sat_pipeline.Model _, Some "unsat" -> Some ("sat, but " ^ oracle ^ " says unsat")
    | Sat_pipeline.Refutation _, Some "sat" -> Some ("unsat, but " ^ oracle ^ " says sat")
    | Sat_pipeline.Refutation {replay = Some (Sat_pipeline.Refused {reason; _}); _}, _ ->
        Some ("kernel replay refused the refutation: " ^ reason)
    | Sat_pipeline.Refutation {replay = Some (Sat_pipeline.Unfinished _); _}, _ ->
        Some "the kernel replay exceeded 60 s on a small instance"
    | Sat_pipeline.Refutation {replay = Some (Sat_pipeline.Accepted {grade; _}); _}, _ when grade <> "I" ->
        Some ("the replayed refutation has grade " ^ grade)
    | Sat_pipeline.Unknown, _ -> Some "the solver answered Unknown with ample fuel"
    | Sat_pipeline.Timeout, _ -> Some "the solver exceeded 60 s on a small instance"
    | _ -> None in
  Option.iter (report options case problem) failure;
  Option.is_none failure

let () =
  let rec parse options = function
    | "--seed" :: value :: rest -> parse {options with seed = int_of_string value} rest
    | "--count" :: value :: rest -> parse {options with count = int_of_string value} rest
    | "--variables" :: value :: rest -> parse {options with variables = int_of_string value} rest
    | "--ratio" :: value :: rest -> parse {options with ratio = float_of_string value} rest
    | "--defects" :: directory :: rest -> parse {options with defects = directory} rest
    | [] -> options
    | _ -> prerr_endline "usage: sat_fuzz.exe [--seed S] [--count N] [--variables V] [--ratio R] [--defects DIRECTORY]";
      exit 2 in
  let options = parse {seed = 1; count = 1000; variables = 20; ratio = 2.5;
                       defects = "/tmp/graded-programme/solvers/inbox"} (List.tl (Array.to_list Sys.argv)) in
  let passed = List.init options.count (check options) |> List.filter Fun.id |> List.length in
  Printf.printf "%d of %d cases agree (seed %d, at most %d variables, ratio %g)\n" passed options.count
    options.seed options.variables options.ratio;
  if passed <> options.count then exit 1
