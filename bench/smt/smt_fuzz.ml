(** Random SMT-LIB scripts checked against z3. *)
module Json = Graded_wire.Json

type options = { seed : int; count : int; logic : string; size : int; defects : string }

let pick random items = List.nth items (Random.State.int random (List.length items))

let rec uninterpreted_term random depth =
  if depth = 0 || Random.State.int random 3 = 0 then pick random ["a"; "b"; "c"; "d"]
  else match Random.State.int random 3 with
    | 0 -> Printf.sprintf "(f %s)" (uninterpreted_term random (depth - 1))
    | 1 -> Printf.sprintf "(g %s %s)" (uninterpreted_term random (depth - 1)) (uninterpreted_term random (depth - 1))
    | _ -> Printf.sprintf "(h %s)" (pick random ["p"; "q"; "(= a b)"])

let uninterpreted_atom random =
  match Random.State.int random 4 with
  | 0 | 1 -> Printf.sprintf "(= %s %s)" (uninterpreted_term random 2) (uninterpreted_term random 2)
  | 2 -> Printf.sprintf "(r %s)" (uninterpreted_term random 2)
  | _ -> pick random ["p"; "q"]

let coefficient random = pick random ["1"; "2"; "3"; "(- 1)"; "(- 2)"; "(/ 1 2)"; "(/ 3 2)"]

let linear_term random =
  let terms = List.init (1 + Random.State.int random 3) (fun _ ->
      Printf.sprintf "(* %s %s)" (coefficient random) (pick random ["x"; "y"; "z"; "w"])) in
  Printf.sprintf "(+ %s %s)" (String.concat " " terms) (pick random ["0"; "1"; "(- 1)"; "2.5"])

let arithmetic_atom random =
  Printf.sprintf "(%s %s %s)" (pick random ["<="; "<"; ">="; ">"; "="]) (linear_term random) (linear_term random)

let rec formula random atom depth =
  if depth = 0 || Random.State.int random 3 = 0 then atom random
  else
    let sub () = formula random atom (depth - 1) in
    match Random.State.int random 7 with
    | 0 -> Printf.sprintf "(and %s %s)" (sub ()) (sub ())
    | 1 -> Printf.sprintf "(or %s %s)" (sub ()) (sub ())
    | 2 -> Printf.sprintf "(not %s)" (sub ())
    | 3 -> Printf.sprintf "(=> %s %s)" (sub ()) (sub ())
    | 4 -> Printf.sprintf "(xor %s %s)" (sub ()) (sub ())
    | 5 -> Printf.sprintf "(ite %s %s %s)" (sub ()) (sub ()) (sub ())
    | _ -> Printf.sprintf "(= %s %s)" (sub ()) (sub ())

let script options case =
  let random = Random.State.make [|options.seed; case|] in
  let header, atom = match options.logic with
    | "QF_UF" ->
        "(declare-sort U 0)\n(declare-fun a () U)\n(declare-fun b () U)\n(declare-fun c () U)\n\
         (declare-fun d () U)\n(declare-fun f (U) U)\n(declare-fun g (U U) U)\n(declare-fun h (Bool) U)\n\
         (declare-fun r (U) Bool)\n(declare-fun p () Bool)\n(declare-fun q () Bool)\n", uninterpreted_atom
    | _ -> "(declare-fun x () Real)\n(declare-fun y () Real)\n(declare-fun z () Real)\n(declare-fun w () Real)\n",
           arithmetic_atom in
  let assertions = List.init options.size (fun _ -> Printf.sprintf "(assert %s)\n" (formula random atom 3)) in
  Printf.sprintf "(set-logic %s)\n%s%s(check-sat)\n" options.logic header (String.concat "" assertions)

let report options case text message =
  let path = Filename.concat options.defects
      (Printf.sprintf "S13-defect-smt-fuzz-%s-%d-%d.md" options.logic options.seed case) in
  Out_channel.with_open_bin path (fun output ->
      Printf.fprintf output "# Generated SMT engine disagreement (%s fuzz seed %d, case %d)\n\n%s\n\n\
                             Reproduce: `bench/smt/smt_fuzz.exe --logic %s --seed %d --size %d` (case %d).\n\n\
                             ```smt2\n%s```\n" options.logic options.seed case message options.logic
        options.seed options.size case text);
  Printf.printf "case %d: %s (%s)\n%!" case message path

type verdict = Agree | Inconclusive | Disagree

let check options case =
  let text = script options case in
  let directory = Filename.temp_dir "graded-smt-fuzz-" "" in
  let path = Filename.concat directory "case.smt2" in
  Out_channel.with_open_bin path (fun output -> output_string output text);
  let finish verdict = Sys.remove path; Sys.rmdir directory; verdict in
  let reference = Bench_reference.run ~solver:"z3" ~language:Bench_reference.Smtlib ~timeout:30. ~path in
  let expected = match Json.member_opt "answer" reference with
    | Some (Json.String ("sat" | "unsat" as answer)) -> Some answer
    | _ -> None in
  let run = Smt_solve.run ~steps:1_000_000_000 ~deadline:(Unix.gettimeofday () +. 30.) text in
  match run.answer, expected with
  | Unsupported reason, _ ->
      report options case text ("the front end refused the script: " ^ reason); finish Disagree
  | Invalid_model, _ ->
      report options case text "the engine's model fails the check of the asserted formulas";
      finish Disagree
  | Invalid_refutation reason, _ ->
      report options case text ("the engine's refutation fails the independent certificate checker: " ^ reason);
      finish Disagree
  | (Sat _ | Unsat _), Some expected when Smt_solve.answer_text run.answer <> expected ->
      report options case text (Printf.sprintf "the engine answered %s, z3 %s"
                                  (Smt_solve.answer_text run.answer) expected);
      finish Disagree
  | (Sat _ | Unsat _), Some _ -> finish Agree
  | (Sat _ | Unsat _ | Unknown _ | Timeout), _ -> finish Inconclusive

let () =
  let rec parse options = function
    | "--seed" :: value :: rest -> parse {options with seed = int_of_string value} rest
    | "--count" :: value :: rest -> parse {options with count = int_of_string value} rest
    | "--logic" :: ("QF_UF" | "QF_LRA" as logic) :: rest -> parse {options with logic} rest
    | "--size" :: value :: rest -> parse {options with size = int_of_string value} rest
    | "--defects" :: directory :: rest -> parse {options with defects = directory} rest
    | [] -> options
    | _ -> prerr_endline "usage: smt_fuzz.exe [--seed S] [--count N] [--logic QF_UF|QF_LRA] [--size K] [--defects DIRECTORY]";
      exit 2 in
  let options = parse {seed = 1; count = 200; logic = "QF_UF"; size = 4;
                       defects = "/tmp/graded-programme/solvers/inbox"} (List.tl (Array.to_list Sys.argv)) in
  if not (Bench_reference.available "z3") then (prerr_endline "smt_fuzz.exe needs z3"; exit 2);
  let verdicts = List.init options.count (check options) in
  let count verdict = List.length (List.filter ((=) verdict) verdicts) in
  Printf.printf "%s seed %d: %d agree, %d inconclusive, %d disagree, of %d cases\n" options.logic options.seed
    (count Agree) (count Inconclusive) (count Disagree) options.count;
  if count Disagree > 0 then exit 1
