(** Checked source loading, planning and explicitly unverified native output.
    Checked native publication still requires target/byte evidence. *)
open Graded
open Graded_codegen
module J = Graded_wire.Json

let synopsis = "graded_cli export plan --root DIRECTORY --profile FILE [--jobs N] [--quiet] [--json FILE] [--events FILE]\n       graded_cli export generate --root DIRECTORY --profile FILE --output DIRECTORY --external-contract [--jobs N] [--quiet] [--target NAME] [--validate [--compiler PROGRAM] [--compiler-timeout SECONDS] [--include DIRECTORY]...] [--json FILE] [--events FILE]\n       graded_cli export toolchain --profile FILE [--target NAME] [--compiler PROGRAM] [--compiler-timeout SECONDS] [--json FILE]"

let output_path path =
  let path = Filename.concat (Unix.realpath (Filename.dirname path)) (Filename.basename path) in
  if Sys.file_exists path then raise (Runtime_options.Usage ("output already exists: " ^ path));
  path

let complete_report path text =
  let temporary, channel = Filename.open_temp_file ~temp_dir:(Filename.dirname path) ".graded-export-" ".json" in
  Fun.protect ~finally:(fun () -> close_out_noerr channel; Sys.remove temporary) (fun () ->
      output_string channel text; output_char channel '\n'; close_out channel;
      (* Linking the complete temporary file refuses concurrent overwrites,
         and readers never observe a partly written report. *)
      Unix.link temporary path)

let toolchains registry (profile : Profile.t) ~target ~compiler ~seconds ~json_path =
  let targets = match target with
    | None -> profile.targets
    | Some name ->
        (match List.find_opt (fun (target : Profile.target) -> String.equal target.name name) profile.targets with
         | Some target -> [target] | None -> raise (Runtime_options.Usage ("unknown configured target " ^ name))) in
  if Option.is_some compiler && List.length targets <> 1 then
    raise (Runtime_options.Usage "--compiler requires one selected target; use --target NAME");
  let observations = List.map (fun (target : Profile.target) ->
      let compatibility = Option.get (Backend.profile registry target.profile) in
      let (module B : Backend.S) = Option.get (Backend.find registry compatibility.backend) in
      target.name, Toolchain.probe ?program:compiler ~seconds B.toolchain compatibility) targets in
  List.iter (fun (name, result) -> match result with
      | Ok observation -> Printf.printf "Target %s\n%s\n" name (Toolchain.text observation)
      | Error problems -> List.iter (fun problem -> prerr_endline (name ^ ": " ^ Problem.text problem)) problems) observations;
  Option.iter (fun path -> complete_report path (J.encode (J.Object ["schema", J.integer 1;
      "toolchains", J.Array (List.map (fun (name, result) -> J.Object ["target", J.String name;
        "observation", (match result with Ok observation -> Toolchain.json observation | Error _ -> J.Null);
        "problems", J.Array (match result with Ok _ -> [] | Error problems -> List.map Problem.json problems)]) observations)]))) json_path;
  if List.for_all (function _, Ok observation -> observation.Toolchain.compatible | _, Error _ -> false) observations then 0 else 1

let run () =
  let profile_path = ref None and json_path = ref None and events_path = ref None in
  let target = ref None and compiler = ref None and compiler_seconds = ref 5. in
  let output = ref None and external_contract = ref false and validate = ref false and quiet = ref false in
  let includes = ref [] in
  let extra = [
    "--quiet", Arg.Set quiet, " Write no progress to standard error";
    "--profile", Arg.String (fun path -> profile_path := Some path), "FILE Read a version-one TOML export profile";
    "--json", Arg.String (fun path -> json_path := Some path), "FILE Write the complete report";
    "--events", Arg.String (fun path -> events_path := Some path), "FILE Write live JSONL symbol transitions";
    "--target", Arg.String (fun name -> target := Some name), "NAME Select one configured native/toolchain target";
    "--compiler", Arg.String (fun program -> compiler := Some program), "PROGRAM Override the selected target compiler";
    "--output", Arg.String (fun path -> output := Some path), "DIRECTORY Atomically publish a new generated package";
    "--external-contract", Arg.Set external_contract, " Publish native candidates with explicit unverified target obligations";
    "--validate", Arg.Set validate, " Compile every generated unit using the selected compiler/profile";
    "--include", Arg.String (fun directory ->
        if not (Sys.file_exists directory && Sys.is_directory directory) then
          raise (Runtime_options.Usage ("--include names no directory: " ^ directory));
        includes := Unix.realpath directory :: !includes),
      "DIRECTORY Search DIRECTORY, after the generated units and before the SDK's OCaml runtime, for the compiled external modules they name: OCaml interfaces, or Rust crates lib<name>.rlib, such as the Rust runtime's (repeatable)";
    "--compiler-timeout", Arg.Float (fun seconds ->
        if not (Float.is_finite seconds) || seconds <= 0. then raise (Runtime_options.Usage "--compiler-timeout must be positive and finite");
        compiler_seconds := seconds), "SECONDS Bound the processor time of each native compiler invocation (default 5)"] in
  let options, arguments = Runtime_options.parse ~usage:synopsis ~extra () in
  let mode = match arguments with ["export"; ("plan" | "toolchain" | "generate" as mode)] -> mode
    | _ -> raise (Runtime_options.Usage "export takes plan, generate or toolchain") in
  if mode = "toolchain" && Option.is_some !events_path then raise (Runtime_options.Usage "--events belongs to export plan and export generate");
  if mode = "plan" && List.exists (fun name -> List.mem name options.given) ["--target"; "--compiler"; "--compiler-timeout"] then
    raise (Runtime_options.Usage "--target, --compiler and --compiler-timeout belong to export toolchain");
  if mode <> "generate" && List.exists (fun name -> List.mem name options.given)
      ["--output"; "--external-contract"; "--validate"; "--include"] then
    raise (Runtime_options.Usage "--output, --external-contract, --validate and --include belong to export generate");
  if mode = "generate" && Option.is_none !output then raise (Runtime_options.Usage "export generate requires --output DIRECTORY");
  (* Checked native publication needs a target semantic model and
     final-byte evidence, which no target has yet; refuse before loading
     anything rather than after generating every target. *)
  if mode = "generate" && not !external_contract then
    raise (Runtime_options.Usage "export generate requires --external-contract, which selects uncertified native \
                                  candidates: checked native publication needs a target semantic model and final-byte evidence");
  if mode = "generate" && not !validate && (Option.is_some !compiler || List.mem "--compiler-timeout" options.given) then
    raise (Runtime_options.Usage "--compiler and --compiler-timeout require --validate when generating code");
  if mode = "generate" && not !validate && not (List.is_empty !includes) then raise (Runtime_options.Usage "--include requires --validate");
  let includes = List.rev !includes in
  let profile_path = match !profile_path with Some path -> path | None -> raise (Runtime_options.Usage ("export " ^ mode ^ " requires --profile FILE")) in
  let json_path = Option.map output_path !json_path and events_path = Option.map output_path !events_path in
  let output = Option.map output_path !output in
  if Option.is_some json_path && json_path = events_path then raise (Runtime_options.Usage "JSON and event outputs must be different files");
  if Option.is_some output && (output = json_path || output = events_path) then
    raise (Runtime_options.Usage "package, JSON and event outputs must be different paths");
  match In_channel.with_open_bin profile_path (Profile.read ~uri:profile_path) with
  | Error problems -> List.iter (fun problem -> prerr_endline (Problem.text problem)) problems; 1
  | Ok profile ->
      let profile = if mode = "generate" then match !target with
        | None -> profile
        | Some name ->
            (match List.find_opt (fun (target : Profile.target) -> target.name = name) profile.targets with
             | Some target -> {profile with targets = [target]}
             | None -> raise (Runtime_options.Usage ("unknown configured target " ^ name))) else profile in
      if mode = "generate" && Option.is_some !compiler && List.length profile.targets <> 1 then
        raise (Runtime_options.Usage "--compiler requires one generated target; use --target NAME");
      let registry = Backend.defaults in
      let configuration = List.concat_map (fun (target : Profile.target) ->
          match Backend.profile registry target.profile with
          | None -> [Problem.make Problem.Profile ("unknown compatibility profile " ^ target.profile)]
          | Some compatibility ->
              let (module B : Backend.S) = Option.get (Backend.find registry compatibility.backend) in
              match B.settings ~profile:compatibility target.options with Ok _ -> [] | Error problems -> problems) profile.targets in
      if not (List.is_empty configuration) then (List.iter (fun p -> prerr_endline (Problem.text p)) configuration; 1) else
      if mode = "toolchain" then toolchains registry profile ~target:!target ~compiler:!compiler ~seconds:!compiler_seconds ~json_path else
      let setup = Runtime_options.setup options in
      let {Runtime_options.base; read; backend; _} = setup in
      let names = List.map Theory_name.of_string profile.theories in
      let root, read = Runtime_options.roots read names in
      let progress = if !quiet then None else Some (Export_progress.create ()) in
      let phase text = Option.iter (fun progress -> Export_progress.phase progress text) progress in
      let report f = Option.iter f progress in
      phase (Printf.sprintf "loading %d theor%s and their imports (%d jobs)" (List.length names)
               (if List.length names = 1 then "y" else "ies") options.jobs);
      (* Every theory of the closure is counted as it becomes ready, and one
         whose check took a second or more, as checking from source rather
         than installing an image does, is named with how long it took. *)
      let begun = Hashtbl.create 64 and begun_lock = Mutex.create () in
      let closure = Atomic.make 0 and ready = Atomic.make 0 in
      let on_activity (activity : Theory_loader.activity) = Option.iter (fun progress ->
          let note = Export_progress.note progress in
          match activity with
          | Closure count ->
              Atomic.set closure count;
              note (Printf.sprintf "%d theories in the closure of the profile's theories" count)
          | Checking theory ->
              Mutex.protect begun_lock (fun () -> Hashtbl.replace begun (Theory_name.to_string theory) (Unix.gettimeofday ()))
          | Checked theory ->
              let name = Theory_name.to_string theory in
              let count = 1 + Atomic.fetch_and_add ready 1 in
              let took = Option.map (fun started -> Unix.gettimeofday () -. started)
                  (Mutex.protect begun_lock (fun () -> Hashtbl.find_opt begun name)) in
              (match took with
               | Some seconds when seconds >= Export_progress.slow_seconds ->
                   note (Printf.sprintf "checked %s in %.2fs (%d of %d theories ready)" name seconds count (Atomic.get closure))
               | _ -> if count mod 100 = 0 then note (Printf.sprintf "%d of %d theories ready" count (Atomic.get closure)))
          | Discovering _ | Queued _ | Finished _ | Commands _ | Check_failed _ | Surveying _ | Waiting _ | Acquired _
          | Awaiting _ | Warned _ -> ())
          progress in
      let loaded = Theory_loader.load ~jobs:options.jobs ~backend:(backend ()) ~on_activity
          (Theory_loader.create ?verifier:(Runtime_options.verifier setup) base) ~read root in
      Runtime_options.report_artefacts setup;
      phase "theories loaded";
      match loaded with
      | Error diagnostic -> Format.eprintf "%a@." (Diagnostic.pp ?uri:None) diagnostic; 1
      | Ok (loader, entry) ->
          let inputs = Source_inventory.of_loader loader in
          let contexts = List.map (fun (_, (entry : Theory_loader.entry)) -> entry.theory) (Theory_loader.entries loader) in
          let with_events f = match events_path with
            | None -> f (fun _ _ -> ())
            | Some path ->
                let channel = open_out_gen [Open_wronly; Open_creat; Open_excl; Open_binary] 0o600 path in
                Fun.protect ~finally:(fun () -> close_out_noerr channel) (fun () ->
                f (fun target event ->
                    output_string channel (J.encode (J.Object ["target", J.String target; "event", event]));
                    output_char channel '\n'; flush channel)) in
          let control () = Search_control.start {Search_control.default with max_steps = profile.max_steps} in
          with_events (fun emit ->
          let prepared = List.map (fun (target : Profile.target) ->
              let on_event event = emit target.name (Plan.event_json event); report (fun progress -> Export_progress.plan progress event) in
              phase (Printf.sprintf "planning target %s: %d roots, closing over every symbol they call" target.name (List.length profile.roots));
              (* Every phase of preparing the target, from its mappings to its
                 plan, spends one budget, the profile's; a phase that exhausts it
                 is a problem of the target naming the phase. *)
              let control = control () in
              let phase_of name action =
                try action () with exn when Option.is_some (Control_exception.exhaustion exn) ->
                  Error [Problem.phase_resource_limit ~target:target.name ~phase:name ~max_steps:profile.max_steps exn] in
              let implementations = phase_of "selecting its implementations" (fun () ->
                  Profile.implementation_selection entry.theory profile target) in
              let refused problems =
                emit target.name (J.Object ["kind", J.String "configuration"; "state", J.String "failed";
                    "problems", J.Array (List.map Problem.json problems)]);
                Error problems in
              target.name, match implementations with
                | Error problems -> refused problems
                | Ok implementations ->
                    (let compatibility = Option.get (Backend.profile registry target.profile) in
                     let (module B : Backend.S) = Option.get (Backend.find registry compatibility.backend) in
                     let capacity = B.unsigned_capacity ~profile:compatibility in
                     match phase_of "assembling its target mappings" (fun () ->
                         Mapping_configuration.assemble ~control ~world:profile.world ~backend:compatibility.backend ~capacity
                           entry.theory target) with
                     | Error problems -> refused problems
                     | Ok (mappings, target) ->
                         (match phase_of "assembling its quotient operations" (fun () ->
                              Quotient_configuration.assemble ~control ~world:profile.world ~implementations ~contexts
                                entry.theory ~mappings target) with
                          | Error problems -> refused problems
                          | Ok (operations, target) ->
                              match phase_of "planning its symbols" (fun () ->
                                  Ok (Plan.build ~control ~on_event ~implementations ~mappings ~operations ~world:profile.world
                                        ~max_symbols:profile.max_symbols ~inputs ~registry ~profile:target.profile ~contexts
                                        entry.theory profile.roots)) with
                              | Error problems -> refused problems
                              | Ok plan -> Ok (target, plan)))) profile.targets in
          let plans = List.map (fun (name, result) -> name, Result.map snd result) prepared in
          phase (if mode = "generate" then "planning done; generating" else "planning done");
          List.iter (fun (name, plan) -> match plan with
              | Ok plan -> Printf.printf "Target %s\n%s\n" name (Plan.text plan)
              | Error problems -> List.iter (fun p -> prerr_endline (name ^ ": " ^ Problem.text p)) problems) plans;
          (* Under partial publication each target sets aside its own refused
             roots, so one target's refusals never block another target. *)
          let refusals = ref [] in
          let generations = if mode <> "generate" then [] else List.map (fun (target : Profile.target) ->
              let prepared = List.assoc target.name prepared in
              target.name, match prepared with
                | Error problems -> Error problems
                | Ok (target, plan) ->
                    let generate ?memo plan = Generation.build ~control:(control ()) ~world:profile.world ?memo ~jobs:options.jobs
                        ~configuration:profile.text
                        ~on_event:(fun event -> emit target.name (Generation.event_json event); report (fun progress -> Export_progress.generation progress event))
                        ~on_functional_event:(fun event -> emit target.name (Functional_program.event_json event); report (fun progress -> Export_progress.functional progress event))
                        ~on_native_event:(fun event -> emit target.name (Functional_native.event_json event); report (fun progress -> Export_progress.native progress event))
                        ~on_diagnostics:(fun problems -> emit target.name (Generation.diagnostics_json problems); report (fun progress -> Export_progress.diagnostics progress problems))
                        ~on_phase:(fun text -> phase ("target " ^ target.name ^ ": " ^ text))
                        ~registry ~target entry.theory plan in
                    if not profile.partial then Ok (generate plan) else
                    let result = Partial_export.build ~generate:(fun ~memo plan -> generate ~memo plan) plan in
                    refusals := (target.name, result.refused) :: !refusals;
                    List.iter (fun (refusal : Partial_export.refusal) ->
                        emit target.name (J.Object ["kind", J.String "refusal"; "refusal", Partial_export.refusal_json refusal]))
                      result.refused;
                    Option.to_result ~none:[Problem.make Problem.PartialEmpty "partial publication refused every root of this target"]
                      result.generation) profile.targets in
          let refusals = List.rev !refusals in
          let publication_problems = ref [] and validations = ref [] in
          let publication = if mode <> "generate" then None else
            let complete = List.filter_map (function name, Ok result when Generation.successful result -> Some (name, result) | _ -> None) generations in
            if (if profile.partial then List.is_empty complete else List.length complete <> List.length generations) then None else
            let targets = complete in
            let validate ~directory =
              if not !validate then Ok (J.Object ["requested", J.Bool false; "validated", J.Bool false]) else begin
                validations := List.map (fun (name, generation) ->
                    let target = List.find (fun (target : Profile.target) -> target.name = name) profile.targets in
                    let result = Native_validation.run ?compiler:!compiler ~seconds:!compiler_seconds ~includes ~sdk:options.sdk ~registry ~target
                        ~directory:(Filename.concat directory name) generation in
                    List.iter (fun (root : Generation.root) -> emit name (J.Object ["kind", J.String "validation";
                        "symbol", Plan.reference root.constant; "state", J.String (if result.validated then "validated" else "failed");
                        "problems", J.Array (List.map Problem.json result.problems)])) generation.roots;
                    name, result) targets;
                let problems = List.concat_map (fun (_, result) -> result.Native_validation.problems) !validations in
                if List.is_empty problems && List.for_all (fun (_, result) -> result.Native_validation.validated) !validations then
                  Ok (J.Object ["requested", J.Bool true; "validated", J.Bool true;
                    "targets", J.Array (List.map (fun (name, result) -> J.Object ["name", J.String name; "validation", Native_validation.json result]) !validations)])
                else Error (if List.is_empty problems then [Problem.make Problem.CompilerBuild "native validation did not validate every generated unit"] else problems)
              end in
            match Publication.publish_external ~output:(Option.get output) ~targets ~validate () with
            | Error problems -> publication_problems := problems; None
            | Ok published ->
                List.iter (fun (name, generation) -> List.iter (fun (root : Generation.root) ->
                    emit name (J.Object ["kind", J.String "publication"; "symbol", Plan.reference root.constant;
                      "state", J.String "published"; "mode", J.String "external-contract"])) generation.Generation.roots) targets;
                Printf.printf "Published external-contract candidates at %s (native code is uncertified)\n" published.path;
                Some published in
          (* A refused publication, a failed validation among them, is
             reported as the progress reporter reports a symbol's problems,
             so that no refused export reads as free of problems. *)
          List.iter (fun problem -> prerr_endline ("problem: " ^ Problem.text problem)) !publication_problems;
          if mode = "generate" && Option.is_none publication then
            List.iter (function name, Ok generation -> List.iter (fun (root : Generation.root) ->
                emit name (J.Object ["kind", J.String "publication"; "symbol", Plan.reference root.constant;
                  "state", J.String "failed"; "problems", J.Array (List.map Problem.json !publication_problems)])) generation.Generation.roots
              | _, Error _ -> ()) generations;
          if mode = "generate" && profile.partial then
            List.iter (function name, Ok (plan : Plan.t) -> List.iter (fun (written, problems) ->
                List.iter (fun problem -> prerr_endline (name ^ ": refused root " ^ written ^ ": " ^ Problem.text problem)) problems)
                plan.unresolved | _, Error _ -> ()) plans;
          List.iter (fun (name, refused) -> List.iter (fun (refusal : Partial_export.refusal) ->
              List.iter (fun problem -> prerr_endline (name ^ ": refused " ^ Symbol_reference.name refusal.root ^ ": " ^ Problem.text problem))
                refusal.problems) refused) refusals;
          List.iter (function _, Ok result ->
              List.iter (fun (root : Generation.root) -> List.iter (fun problem -> prerr_endline (Problem.text problem)) root.problems) result.Generation.roots;
              List.iter (fun problem -> prerr_endline (Problem.text problem)) result.problems
            | _, Error _ -> ()) generations;
          Option.iter (fun path -> complete_report path (J.encode ~max_bytes:(64 * 1024 * 1024)
                  (J.Object ["schema", J.integer 1; "targets", J.Array (List.map (fun (name, plan) ->
                       J.Object ["name", J.String name;
                         "plan", (match plan with Ok plan -> Plan.json plan | Error _ -> J.Null);
                         "generation", (match List.assoc_opt name generations with Some (Ok generation) -> Generation.json generation | _ -> J.Null);
                         "refused", (match List.assoc_opt name refusals with
                           | Some refused -> J.Array (List.map Partial_export.refusal_json refused) | None -> J.Null);
                         "problems", J.Array (match plan with Ok _ -> [] | Error problems -> List.map Problem.json problems)]) plans);
                    "problems", J.Array (List.map Problem.json !publication_problems);
                    "publication", Option.fold ~none:J.Null ~some:(fun published -> J.Object [
                      "path", J.String published.Publication.path; "storage", J.String published.storage;
                      "mode", J.String "external-contract"; "certified", J.Bool false]) publication;
                    "validation", J.Array (List.map (fun (name, result) -> J.Object ["target", J.String name;
                      "validation", Native_validation.json result]) !validations)]))) json_path;
          report Export_progress.summary;
          (* The detailed package manifest is independent of this optional
             report. Never infer publication or native certification from a plan. *)
          if mode = "generate" then (if Option.is_some publication then 0 else 1)
          else if List.for_all (function _, Ok plan -> Plan.successful plan | _, Error _ -> false) plans then 0 else 1)
