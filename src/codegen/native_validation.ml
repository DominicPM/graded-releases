[@@@warning "+4"]

open Graded
module J = Graded_wire.Json
type execution = {invocation : string; arguments : string list; output : string; attempted : bool; succeeded : bool;
                  process_status : Unix.process_status option; refusal : Graded_host.Process_run.refusal_reason option;
                  entrypoint_before : Compiler_identity.t option; entrypoint_after : Compiler_identity.t option;
                  entrypoint_unchanged : bool}
type edition_status = Not_required | Accepted | Refused | Not_checked
type edition_check = {description : string; arguments : string list; status : edition_status; problems : Problem.t list}
type t = {toolchain : Toolchain.observation option; edition_checks : edition_check list; executions : execution list;
          validated : bool; edition_checked : bool; problems : Problem.t list}
(* The opening lines of a compiler's output, which name the first error,
   cut short, if at all, between characters. *)
let opening output =
  let lines = List.filter_map (fun line -> let line = String.trim line in if line = "" then None else Some line)
      (String.split_on_char '\n' output) in
  let text = String.concat " " (List.filteri (fun index _ -> index < 4) lines) in
  let rec boundary index = if index > 0 && Char.code text.[index] land 0xC0 = 0x80 then boundary (index - 1) else index in
  if String.length text <= 400 then text else String.sub text 0 (boundary 400) ^ "..."
let run ?control ?compiler ?(seconds = 30.) ?(includes = []) ?sdk ~registry ~(target : Profile.target) ~directory generation =
  if not (Float.is_finite seconds) || seconds <= 0. then invalid_arg "native compiler timeout must be positive and finite";
  let control = Search_control.resolve control in
  let failed ?toolchain ?(edition_checks = []) ?(executions = []) problems =
    {toolchain; edition_checks; executions; validated = false; edition_checked = false; problems} in
  let profile = generation.Generation.plan.profile in
  if target.profile <> profile.id then failed [Problem.make Problem.Profile "native validation target differs from its generation profile"] else
  match Backend.find registry profile.backend with
  | None -> failed [Problem.make Problem.Backend "native validation backend is not registered"]
  | Some (module B) -> match B.settings ~profile target.options with
  | Error problems -> failed problems
  | Ok settings ->
      let build = Option.map (fun (module N : Generator.S with type settings = B.settings) ->
          let runtime = Option.fold ~none:[] ~some:(fun sdk -> List.filter Sys.file_exists (N.runtime_directories ~sdk)) sdk in
          N.build settings ~includes:(includes @ runtime)) B.generator in
      match build, generation.candidate with
  | None, _ | _, None -> failed [Problem.make Problem.Build "native validation requires a complete generated candidate"]
  | Some build, Some candidate ->
      match Toolchain.probe ~control ?program:compiler ~seconds:(min seconds 5.) B.toolchain profile with
      | Error problems -> failed problems
      | Ok observation when not observation.compatible -> failed ~toolchain:observation observation.problems
      | Ok observation ->
          match build ~directory ~edition:profile.edition candidate.artifacts with
          | Error problems -> failed ~toolchain:observation problems
          | Ok commands ->
              let pending (command : Native.command) =
                Search_control.step control;
                {description = command.description; arguments = command.arguments; status = Not_checked; problems = []} in
              let rec check_edition checked = function
                | [] -> List.rev checked, []
                | (command : Native.command) :: rest ->
                    Search_control.step control;
                    let status, problems = (match profile.edition with
                     | None -> Not_required, []
                     | Some edition -> match Toolchain.verify_edition ~control B.toolchain ~edition ~arguments:command.arguments with
                         | Ok () -> Accepted, []
                         | Error problems -> Refused, List.map (fun (problem : Problem.t) ->
                             {problem with Problem.message = command.description ^ ": " ^ problem.message}) problems) in
                    let check = {description = command.description; arguments = command.arguments; status; problems} in
                    if problems <> [] then List.rev_append checked (check :: List.map pending rest), problems else
                    check_edition (check :: checked) rest in
              let edition_checks, problems = check_edition [] commands in
              if problems <> [] then failed ~toolchain:observation ~edition_checks problems else
              let executions = ref [] in
              (* A snapshot runs no child, so it has the elapsed safety net
                 of a probe's processor limit as its deadline. *)
              let inspect () = Compiler_identity.capture ~control ~seconds:(10. *. min seconds 5.) observation.invocation in
              let changed message = Problem.make Problem.CompilerChanged message in
              let snapshot = function Ok snapshot -> Some snapshot | Error _ -> None in
              let unchanged = function Some actual -> Compiler_identity.equal observation.entrypoint_before actual | None -> false in
              let failed_command problems = failed ~toolchain:observation ~edition_checks ~executions:(List.rev !executions) problems in
              let record (command : Native.command) ~before ~after ~attempted ~output ~process_status ~refusal =
                let succeeded = process_status = Some (Unix.WEXITED 0) && Option.is_none refusal in
                executions := {invocation = observation.invocation; arguments = command.arguments; output; attempted; succeeded;
                  process_status; refusal;
                  entrypoint_before = before; entrypoint_after = after;
                  entrypoint_unchanged = unchanged before && unchanged after} :: !executions in
              let rec run = function
                | [] -> {toolchain = Some observation; edition_checks; executions = List.rev !executions;
                    validated = not (List.is_empty commands); edition_checked = Option.is_some profile.edition && not (List.is_empty commands);
                    problems = if List.is_empty commands then [Problem.make Problem.CompilerBuild "backend supplied no native build commands"] else []}
                | (command : Native.command) :: rest ->
                    Search_control.step control;
                    let cancelled () = try Search_control.poll control; false with Search_control.Cancelled -> true in
                    let before = inspect () in
                    if not (unchanged (snapshot before)) then begin
                      record command ~before:(snapshot before) ~after:None ~attempted:false ~output:"" ~process_status:None ~refusal:None;
                      let details, problems = match before with
                        | Error problems -> "; the current entrypoint could not be observed", problems
                        | Ok actual -> ": " ^ Compiler_identity.describe observation.entrypoint_before ^
                            " -> " ^ Compiler_identity.describe actual, [] in
                      failed_command (changed ("observed entrypoint snapshot changed before " ^ command.description ^ details) :: problems)
                    end else
                    let process = try
                      let result = Graded_host.Process_run.run_recorded ~max_output:131_072 ~cancelled ~limit:(Graded_host.Process_run.processor seconds)
                          ~description:command.description ~program:observation.invocation ~arguments:command.arguments () in
                      (match result with
                       | Ok result -> result.output, Some result.status, None, []
                       | Error refusal ->
                           let code = match refusal.reason with Graded_host.Process_run.Timeout -> Problem.CompilerTimeout
                             | Output_limit -> Problem.CompilerOutput in
                           refusal.output, refusal.status, Some refusal.reason, [Problem.make code refusal.message])
                    with
                    | Graded_host.Process_run.Cancelled -> raise Search_control.Cancelled
                    | Unix.Unix_error (error, operation, path) ->
                        let message = operation ^ " " ^ path ^ ": " ^ Unix.error_message error in
                        "", None, None, [Problem.make Problem.CompilerBuild message] in
                    let output, process_status, refusal, process_problems = process in
                    let after = inspect () in
                    record command ~before:(snapshot before) ~after:(snapshot after) ~attempted:true ~output ~process_status ~refusal;
                    if not (unchanged (snapshot after)) then
                      failed_command (process_problems @ (changed
                        ("observed entrypoint snapshot changed during " ^ command.description) ::
                        (match after with Error problems -> problems | Ok _ -> [])))
                    else if process_status <> Some (Unix.WEXITED 0) || process_problems <> [] then
                      failed_command (if process_problems <> [] then process_problems else
                      [Problem.make Problem.CompilerBuild (command.description ^
                         (match process_status with
                          | Some (Unix.WSIGNALED signal | Unix.WSTOPPED signal) -> " was ended by " ^ Sys.signal_to_string signal
                          | Some (Unix.WEXITED _) | None -> " failed") ^
                         (match opening output with "" -> "; the compiler wrote nothing" | text -> ": " ^ text))])
                    else run rest in
              run commands
let json validation = J.Object ["validated", J.Bool validation.validated; "certified", J.Bool false;
  "editionChecked", J.Bool validation.edition_checked;
  "editionCheckScope", J.String "driver-command-selection-and-compiler-acceptance";
  "editionChecks", J.Array (List.map (fun (check : edition_check) -> J.Object [
    "description", J.String check.description;
    "arguments", J.Array (List.map (fun argument -> J.String argument) check.arguments);
    "status", J.String (match check.status with Not_required -> "not-required" | Accepted -> "accepted"
      | Refused -> "refused" | Not_checked -> "not-checked");
    "problems", J.Array (List.map Problem.json check.problems)]) validation.edition_checks);
  "toolchain", Option.fold ~none:J.Null ~some:Toolchain.json validation.toolchain;
  "executions", J.Array (List.map (fun execution -> J.Object (Compiler_output.fields execution.output @ [
    "invocation", J.String execution.invocation; "executionAttempted", J.Bool execution.attempted;
    "arguments", J.Array (List.map (fun text -> J.String text) execution.arguments);
    "succeeded", J.Bool execution.succeeded;
    "processStatus", Option.fold ~none:J.Null ~some:(fun status ->
      (* OCaml numbers the signals it knows negatively; the report gives the
         operating system's number and the signal's name. *)
      let signal kind value = J.Object ["kind", J.String kind; "value", J.integer (Sys.signal_to_int value);
                                        "signal", J.String (Sys.signal_to_string value)] in
      match status with
      | Unix.WEXITED value -> J.Object ["kind", J.String "exit"; "value", J.integer value]
      | WSIGNALED value -> signal "signal" value
      | WSTOPPED value -> signal "stopped" value) execution.process_status;
    "refusalReason", Option.fold ~none:J.Null ~some:(function Graded_host.Process_run.Timeout -> J.String "timeout"
      | Output_limit -> J.String "output-limit") execution.refusal;
    "outputComplete", J.Bool (execution.attempted && Option.is_some execution.process_status && Option.is_none execution.refusal);
    "entrypointBefore", Option.fold ~none:J.Null ~some:Compiler_identity.json execution.entrypoint_before;
    "entrypointAfter", Option.fold ~none:J.Null ~some:Compiler_identity.json execution.entrypoint_after;
    "entrypointUnchanged", J.Bool execution.entrypoint_unchanged])) validation.executions);
  "problems", J.Array (List.map Problem.json validation.problems)]
