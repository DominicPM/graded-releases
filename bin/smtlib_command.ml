module Json = Graded_wire.Json

let synopsis =
  "graded_cli smtlib [--timeout SECONDS] [--steps N] [--blasting eager|lazy] [--statistics] \
   [--print-statement | --certify [--work N] [--validate-bytes N]] [--vocabulary THEORY] [--root DIRECTORY] [--library-path DIRECTORY] [--jobs N] SCRIPT.smt2"

(* The SMT-LIB answer to print for a run's answer, with the reason for an
   answer written unknown or unsupported. An answer is [sat] or [unsat]
   only once every check the runner makes has passed: a model checked in
   full, or a refutation that both certificate checkers accept. *)
let response (answer : Smt_solve.answer) ~timeout =
  match answer with
  | Unsat None -> "unsat", None
  | Unsat (Some reason) ->
      "unknown", Some ("the engine refutes the script and its own checker accepts the refutation, but "
                       ^ reason ^ "; --certify proves an unsat answer in the kernel")
  | Sat Passed -> "sat", None
  | Sat (Partial leaves) ->
      "unknown", Some (Printf.sprintf "the runner checks the engine's model only in part, taking the values of \
                                       %d %s from the model on trust" leaves (if leaves = 1 then "term" else "terms"))
  | Sat (Unchecked formulas) ->
      "unknown", Some (Printf.sprintf "the runner cannot evaluate %d of the script's formulas in the \
                                       engine's model" formulas)
  | Unknown reason -> "unknown", Some ("the engine leaves the query undecided: " ^ reason)
  | Invalid_model -> "unknown", Some "the engine's model fails the runner's check"
  | Invalid_refutation reason ->
      "unknown", Some ("the engine's refutation fails the independent certificate checker: " ^ reason)
  | Timeout ->
      let seconds = Option.value timeout ~default:0. in
      "unknown", Some (Printf.sprintf "no answer within the timeout of %g s" seconds)
  | Unsupported reason -> "unsupported", Some ("the front end refuses the script: " ^ reason)

(* The answer for a script whose refutation is not certified, and why. *)
let uncertified reason = "unknown (not certified: " ^ reason ^ ")"

(* A diagnostic's text on one line, and at most 600 bytes of it. *)
let one_line text =
  Graded.Text.truncate ~bytes:600 (String.concat " " (List.filter (( <> ) "")
    (String.split_on_char ' ' (String.map (function '\n' | '\r' | '\t' -> ' ' | c -> c) text))))

(* The outcome of [use] on a private context of the vocabulary's imports,
   with the theories loaded as the options say, and the vocabulary; or why
   the vocabulary cannot be read or the statement does not elaborate, or
   [unfinished] when the deadline stops it. [refused] receives the
   vocabulary when it is read but the outcome is a refusal. *)
let in_private_context options ~vocabulary ~deadline ~unfinished ?(refused = ignore) use =
  let module Environment = Graded_research.Research_environment in
  let module Branches = Graded_research.Research_branches in
  (* The command starts as a solver; loading the statement's imports is checking. *)
  Runtime_options.collect_for Checking;
  let setup = Runtime_options.setup options in
  let elaborate (vocabulary : Smtlib_validation.vocabulary) =
    let imports = vocabulary.imports in
    let authority = Graded.Theory_loader.authority
        ~source_exists:(Graded_editor.Workspace.readable setup.workspace)
        ?verifier:(Runtime_options.verifier setup) ?recorded:(Runtime_options.recorded setup) ?admit:setup.admit setup.base in
    let environment = Environment.create ~jobs:options.jobs ~authority ~backend:(setup.backend ())
        ~before_install:ignore ~build:Graded_build.Build_identity.digest ~workspace:setup.workspace
        setup.base in
    let seconds = if Float.is_finite deadline
      then max 1 (int_of_float (Float.ceil (deadline -. Unix.gettimeofday ()))) else 86_400 in
    let budget = {Graded_research.Research_budget.steps = Graded_research.Research_budget.max_steps;
                  seconds; trace = false} in
    let outcome = match Environment.with_callbacks ~activity:ignore
                          ~cancelled:(fun () -> Unix.gettimeofday () > deadline) (fun () ->
        fst (Environment.with_request budget (fun _control ->
            let context = Branches.open_context environment ~imports () in
            use environment context vocabulary))) with
      | outcome -> outcome
      | exception Graded.Diagnostic.Rejected diagnostic ->
          Error ("the statement does not elaborate: "
                 ^ one_line (Graded_research.Research_diagnostic.text diagnostic))
      | exception Graded.Search_control.Cancelled -> Error unfinished
      | exception exn ->
          match Graded_research.Tool_failure.of_exception exn with
          | Some failure -> Error ("the statement does not elaborate: " ^ one_line failure.error)
          | None -> raise exn in
    if Result.is_error outcome then refused vocabulary;
    outcome in
  let outcome = Result.bind (Smtlib_validation.read_vocabulary setup.workspace vocabulary) elaborate in
  Runtime_options.report_artefacts setup;
  outcome

(* The statement of a script, or why it has none within the deadline. *)
let statement_of ~deadline ~timeout text =
  let statement, _, _ = Smt_solve.monitored ~deadline (fun () ->
      Smtlib_statement.of_script text) in
  match statement with
  | Some outcome -> outcome
  | None -> Error (Printf.sprintf "no statement within the timeout of %g s"
                     (Option.value timeout ~default:0.))

(* The certificate of a script the engine refutes, as its source and its
   account, with whether its translation is validated; or why there is
   none. The source is checked as a theory with those imports checks it. *)
let certificate options ~vocabulary ~deadline ~timeout ~work ~size_limit text =
  match statement_of ~deadline ~timeout text with
  | Error reason -> Error reason
  | Ok statement ->
      let trusted = Smtlib_validation.trusted_reason ~size_limit text in
      let unfinished = "the statement was not proved within the timeout" in
      Result.map (fun certificate -> trusted, certificate)
        (in_private_context options ~vocabulary ~deadline ~unfinished (fun environment context vocabulary ->
             Smtlib_validation.certify environment context vocabulary ~work ~validate:(Option.is_none trusted)
               ~text statement))

(* The answer to print for a script the engine satisfies: [sat] with the
   certificate's source and account; or, with the reason, [sat] whose
   model is untrusted, outside what a certificate validates, or not
   validated, when the kernel refuses its proof. *)
let satisfied options ~vocabulary ~deadline ~size_limit text (run : Smt_solve.run) =
  match Smtlib_validation.satisfiable_reason ~size_limit text run.model, run.model with
  | Some reason, _ -> "sat (model untrusted: " ^ reason ^ ")\n"
  | None, None -> "sat (model untrusted)\n"
  | None, Some entries ->
      match in_private_context options ~vocabulary ~deadline
              ~unfinished:"the model was not validated within the timeout"
              (fun environment context vocabulary ->
                 Smtlib_validation.certify_satisfiable environment context vocabulary ~text entries) with
      | Ok {source; account} -> "sat\n" ^ source ^ "\n" ^ account
      | Error reason -> "sat (model not validated: " ^ reason ^ ")\n"

(* The run's statistics, as the SMT benchmarks record them. *)
let statistics (run : Smt_solve.run) =
  let optional name = Option.fold ~none:[] ~some:(fun value -> [name, Json.String value]) in
  Json.Object (optional "logic" run.logic @ ["answer", Json.String (Smt_solve.answer_text run.answer)]
               @ optional "expected" run.expected
               @ ["seconds", Json.Number (Printf.sprintf "%.6g" run.seconds);
                  "ticks", Json.integer run.ticks] @ run.fields)

(* The engine steps that the proof of a certified answer may take, by
   default: the larger of smt's default and [work_per_tick] times the work
   the engine spent on the script itself, since the proof searches the
   statement's quotation, which the same engine reads with more terms. *)
let work_per_tick = 8

let default_work (run : Smt_solve.run) =
  max Graded.Smt_route.default_work (work_per_tick * run.ticks)

let run () =
  let timeout = ref None and steps = ref 1_000_000_000 in
  let eager_blasting = ref None and show_statistics = ref false and print_statement = ref false in
  let certify = ref false and work = ref None and vocabulary = ref None and size_limit = ref None in
  let extra = [
    "--timeout", Arg.Float (fun value ->
        if not (Float.is_finite value && value > 0.) then
          raise (Runtime_options.Usage "--timeout must be positive and finite");
        timeout := Some value),
    "SECONDS Stop the engine after this wall time and answer unknown (default: no limit)";
    "--steps", Arg.Int (fun value ->
        if value < 1 then raise (Runtime_options.Usage "--steps must be positive");
        steps := value),
    "N The steps of the engine's CDCL loop for each query (default 1000000000)";
    "--blasting", Arg.String (function
        | "eager" -> eager_blasting := Some true
        | "lazy" -> eager_blasting := Some false
        | _ -> raise (Runtime_options.Usage "--blasting takes eager or lazy")),
    "MODE Blast the cone of a bit-vector atom once it is registered (eager) or once it is \
     first assigned (lazy); by default as the engine's limits say";
    "--statistics", Arg.Set show_statistics,
    " Write the run's seconds, work-hook ticks and fields to standard error as JSON";
    "--print-statement", Arg.Set print_statement,
    " Print, instead of an answer, the Graded statement that the script's assertions are \
     unsatisfiable together: the translation that a certified unsat answer proves";
    "--certify", Arg.Set certify,
    " Answer unsat only with the kernel's theorem that the script's text is unsatisfiable, read \
     and given its meaning by the library and refuted through the statement by smt, or, for a \
     script whose translation is trusted, that the statement holds; and sat as an untrusted model";
    "--work", Arg.Int (fun value ->
        if value < 1 then raise (Runtime_options.Usage "--work must be positive");
        work := Some value),
    "N The engine steps that the proof of a certified answer may take (default: the larger of \
     smt's default and 8 times the engine's work-hook ticks on the script)";
    "--validate-bytes", Arg.Int (fun value ->
        if value < 0 then raise (Runtime_options.Usage "--validate-bytes must not be negative");
        size_limit := Some value),
    Printf.sprintf "N The longest script, in bytes, whose translation --certify validates in the kernel; a \
                    longer one's translation is trusted (default %d)" Smtlib_validation.default_size_limit;
    "--vocabulary", Arg.String (fun theory -> vocabulary := Some theory),
    "THEORY The library theory under --root whose imports a statement is read in, each opened; \
     needed by --print-statement and --certify"] in
  let options, arguments = Runtime_options.parse ~extra ~usage:synopsis () in
  let path = match arguments with
    | ["smtlib"; path] -> path
    | _ -> raise (Runtime_options.Usage "smtlib takes one script") in
  if !certify && !print_statement then
    raise (Runtime_options.Usage "--certify and --print-statement exclude each other");
  if Option.is_some !work && not !certify then
    raise (Runtime_options.Usage "--work needs --certify");
  if Option.is_some !size_limit && not !certify then
    raise (Runtime_options.Usage "--validate-bytes needs --certify");
  (match !vocabulary with
   | Some _ when not (!certify || !print_statement) ->
       raise (Runtime_options.Usage "--vocabulary needs --print-statement or --certify")
   | None when !certify || !print_statement ->
       raise (Runtime_options.Usage "--print-statement and --certify need --vocabulary")
   | Some _ | None -> ());
  (* Present whenever a statement is read, as just checked. *)
  let vocabulary () = Option.get !vocabulary in
  match In_channel.with_open_bin path In_channel.input_all with
  | exception Sys_error reason -> prerr_endline ("smtlib: " ^ reason); 1
  | text ->
      let deadline = match !timeout with
        | Some seconds -> Unix.gettimeofday () +. seconds
        | None -> Float.infinity in
      if !print_statement then begin
        (match statement_of ~deadline ~timeout:!timeout text with
         | Ok statement ->
             let unfinished = "the statement was not read back within the timeout" in
             let refused (vocabulary : Smtlib_validation.vocabulary) =
               prerr_string (Smtlib_validation.statement_source ~imports:vocabulary.imports statement) in
             (match in_private_context options ~vocabulary:(vocabulary ()) ~deadline ~unfinished ~refused
                      (fun _ context vocabulary ->
                         let branch = Graded_research.Research_branches.formulate context statement.declaration in
                         match Smtlib_validation.read_back branch with
                         | None -> Ok (Smtlib_validation.statement_source ~imports:vocabulary.imports statement)
                         | Some reason -> Error reason) with
              | Ok source -> print_string source; 0
              | Error reason -> print_endline (uncertified reason); 1)
         | Error reason -> print_endline (uncertified reason); 1)
      end else begin
        let run = Smt_solve.run ?eager_blasting:!eager_blasting ~steps:!steps ~deadline text in
        let status = match run.answer with
          | Unsat _ when !certify ->
              let work = Option.value !work ~default:(default_work run) in
              let size_limit = Option.value !size_limit ~default:Smtlib_validation.default_size_limit in
              (match certificate options ~vocabulary:(vocabulary ()) ~deadline ~timeout:!timeout ~work
                       ~size_limit text with
               | Ok (trusted, {source; account}) ->
                   let answer = match trusted with
                     | None -> "unsat"
                     | Some reason -> "unsat (translation trusted: " ^ reason ^ ")" in
                   print_string (answer ^ "\n" ^ source ^ "\n" ^ account); 0
               | Error reason -> print_endline (uncertified reason); 1)
          | Sat _ when !certify ->
              let size_limit = Option.value !size_limit ~default:Smtlib_validation.default_size_limit in
              print_string (satisfied options ~vocabulary:(vocabulary ()) ~deadline ~size_limit text run); 0
          | Unsat _ | Sat _ | Unknown _ | Invalid_model | Invalid_refutation _ | Timeout | Unsupported _ ->
              let answer, reason = response run.answer ~timeout:!timeout in
              print_endline answer;
              Option.iter (fun reason -> prerr_endline ("smtlib: " ^ reason)) reason;
              if answer = "unsupported" then 1 else 0 in
        if !show_statistics then prerr_endline (Json.encode (statistics run));
        status
      end
