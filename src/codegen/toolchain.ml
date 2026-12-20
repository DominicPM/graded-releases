[@@@warning "+4"]

open Graded
module J = Graded_wire.Json
type edition_verifier = control:Search_control.t -> edition:string -> arguments:string list -> (unit, string) result
type driver = {backend : string; program : string; arguments : string list;
               parse : string -> (Compatibility.version, string) result;
               edition_verifier : edition_verifier option}
let make ~backend ~program ~arguments ~parse =
  if String.equal backend "" || String.equal program "" then invalid_arg "toolchain driver needs a backend and program";
  {backend; program; arguments; parse; edition_verifier = None}
let backend driver = driver.backend
let with_edition_verifier edition_verifier driver = {driver with edition_verifier = Some edition_verifier}
let verify_edition ?control driver ~edition ~arguments =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  let refused message = Error [Problem.make Problem.CompilerEdition
      (driver.backend ^ " command does not verify selected edition " ^ edition ^ ": " ^ message)] in
  match driver.edition_verifier with
  | None -> refused "the driver has no command-edition verifier"
  | Some verify -> (match verify ~control ~edition ~arguments with Ok () -> Ok () | Error message -> refused message)
type observation = {configured_command : string; invocation : string; executable : string;
                    entrypoint_before : Compiler_identity.t; entrypoint_after : Compiler_identity.t option;
                    entrypoint_unchanged : bool; arguments : string list; output : string;
                    version : Compatibility.version; profile : Compatibility.t;
                    version_compatible : bool; compatible : bool; tested : bool; problems : Problem.t list}

let resolve program =
  let usable path = try (Unix.stat path).st_kind = Unix.S_REG && (Unix.access path [Unix.X_OK]; true)
    with Unix.Unix_error _ -> false in
  let candidates = if String.contains program '/' then [program] else
      let paths = Option.value ~default:"/usr/bin:/bin" (Sys.getenv_opt "PATH") in
      List.map (fun path -> Filename.concat (if String.equal path "" then "." else path) program)
        (String.split_on_char ':' paths) in
  match List.find_opt usable candidates with
  | None -> Error ("compiler executable not found: " ^ program)
  | Some path -> Ok (Filename.concat (Unix.realpath (Filename.dirname path)) (Filename.basename path))

let probe ?control ?program ?(seconds = 5.) driver profile =
  if not (Float.is_finite seconds) || seconds <= 0. then invalid_arg "compiler probe timeout must be positive and finite";
  if not (String.equal driver.backend profile.Compatibility.backend) then invalid_arg "toolchain driver belongs to another backend";
  let control = Search_control.resolve control in
  let error code message = Error [Problem.make code message] in
  let status_text = function Unix.WEXITED n -> "exit " ^ string_of_int n
    | WSIGNALED n -> "signal " ^ string_of_int n | WSTOPPED n -> "stopped " ^ string_of_int n in
  let configured_command = Option.value ~default:driver.program program in
  try
  match resolve configured_command with
  | Error message -> error Problem.CompilerMissing message
  | Ok invocation ->
        (* The snapshot runs no child, so it has the elapsed safety net of
           the probe's processor limit as its deadline. *)
        let snapshot_seconds = 10. *. seconds in
        (match Compiler_identity.capture ~control ~seconds:snapshot_seconds invocation with
         | Error problems -> Error problems
         | Ok entrypoint_before ->
        let cancelled () = try Search_control.poll control; false with Search_control.Cancelled -> true in
        let result = Graded_host.Process_run.run_recorded ~max_output:65_536 ~cancelled ~limit:(Graded_host.Process_run.processor seconds)
            ~description:(driver.backend ^ " compiler version probe") ~program:invocation ~arguments:driver.arguments () in
        let after = Compiler_identity.capture ~control ~seconds:snapshot_seconds invocation in
        let entrypoint_after, entrypoint_unchanged, changes = match after with
          | Ok after when Compiler_identity.equal entrypoint_before after -> Some after, true, []
          | Ok after -> Some after, false, [Problem.make Problem.CompilerChanged
              ("observed entrypoint snapshot changed during the version probe: " ^
               Compiler_identity.describe entrypoint_before ^ " -> " ^ Compiler_identity.describe after)]
          | Error failures -> None, false, Problem.make Problem.CompilerChanged
              "observed entrypoint snapshot became unavailable during the version probe" :: failures in
        match result with
        | Error refusal ->
            let code = match refusal.reason with Graded_host.Process_run.Timeout -> Problem.CompilerTimeout
              | Output_limit -> Problem.CompilerOutput in
            let status = Option.fold ~none:"" ~some:(fun status -> "; observed process status: " ^ status_text status) refusal.status in
            Error (Problem.make code (invocation ^ ": " ^ refusal.message ^ status ^ "; captured output prefix: " ^
                Compiler_output.diagnostic refusal.output) :: changes)
        (* Only a clean exit succeeds. *)
        | Ok result -> match[@warning "-4"] result.status with
        | Unix.WEXITED 0 ->
            (match driver.parse result.output with
             | Error message -> Error (Problem.make Problem.CompilerVersion
                 (Text.repair message ^ "; output: " ^ Compiler_output.diagnostic result.output) :: changes)
             | Ok version ->
                 let version_compatible, tested, problems = match Compatibility.compiler profile version with
                   | Ok tested -> true, tested, []
                   | Error message -> false, false, [Problem.make Problem.CompilerMinimum message] in
                 Ok {configured_command; invocation; executable = entrypoint_before.path;
                     entrypoint_before; entrypoint_after; entrypoint_unchanged; arguments = driver.arguments;
                     output = result.output; version; profile; version_compatible;
                     compatible = version_compatible && entrypoint_unchanged; tested; problems = problems @ changes})
        | status ->
            Error (Problem.make Problem.CompilerProcess
              (invocation ^ ": " ^ status_text status ^ "; " ^ Compiler_output.diagnostic result.output) :: changes))
  with
      | Graded_host.Process_run.Cancelled -> raise Search_control.Cancelled
      | Unix.Unix_error (reason, operation, path) ->
          error Problem.CompilerProcess (operation ^ " " ^ path ^ ": " ^ Unix.error_message reason)

let json observation = J.Object (Compiler_output.fields observation.output @ [
    "profile", J.String observation.profile.id; "backend", J.String observation.profile.backend;
    "configuredCommand", J.String observation.configured_command;
    "invocation", J.String observation.invocation; "executable", J.String observation.executable;
    "entrypointBefore", Compiler_identity.json observation.entrypoint_before;
    "entrypointAfter", Option.fold ~none:J.Null ~some:Compiler_identity.json observation.entrypoint_after;
    "entrypointUnchanged", J.Bool observation.entrypoint_unchanged;
    "probeUsable", J.Bool observation.compatible;
    "arguments", J.Array (List.map (fun s -> J.String s) observation.arguments);
    "version", J.String (Compatibility.version_string observation.version);
    "edition", Option.fold ~none:J.Null ~some:(fun s -> J.String s) observation.profile.edition;
    "minimumCompiler", J.String (Compatibility.version_string observation.profile.minimum);
    "versionCompatible", J.Bool observation.version_compatible; "exactVersionTested", J.Bool observation.tested;
    "editionChecked", J.Bool false; "buildValidated", J.Bool false; "certified", J.Bool false;
    "problems", J.Array (List.map Problem.json observation.problems)])
let text observation = Printf.sprintf "%s: %s %s; %s; %s\nConfigured command: %S\nInvocation: %S\nObserved entrypoint snapshot: %s\nSelected edition: %s\n%s" observation.profile.id
    observation.profile.backend (Compatibility.version_string observation.version)
    (if not observation.entrypoint_unchanged then "observed entrypoint changed"
     else if observation.version_compatible then "version compatible" else "below minimum")
    (if observation.tested then "exact version in tested list" else "exact version not in tested list")
    observation.configured_command observation.invocation (Compiler_identity.describe observation.entrypoint_before)
    (Option.value ~default:"none" observation.profile.edition)
    (String.concat "\n" (List.map Problem.text observation.problems))

(* A release, possibly with a build qualifier; a pre-release, however late,
   is not one the profiles stand behind. *)
let stable text =
  match Compatibility.version text with
  | version when Compatibility.prerelease version ->
      Error ("pre-release compiler " ^ Compatibility.version_string version ^ " is not a release")
  | version -> Ok version
  | exception Invalid_argument message -> Error message
let ocaml = make ~backend:"ocaml" ~program:"ocamlc" ~arguments:["-version"]
    ~parse:(fun output -> stable (String.trim output))
let rust_edition ~control ~edition ~arguments =
  Search_control.step control;
  let rest = match arguments with
    | selected :: rest when selected = "--edition=" ^ edition -> Some rest
    | "--edition" :: selected :: rest when selected = edition -> Some rest
    | _ -> None in
  match rest with
  | None -> Error "expected an explicit leading --edition selector for that edition"
  | Some rest ->
      let rec check = function
        | [] -> Ok ()
        | argument :: rest ->
            Search_control.step control;
            if argument = "--edition" || String.starts_with ~prefix:"--edition=" argument then
              Error "repeated or conflicting edition selectors are unsupported"
            else if String.starts_with ~prefix:"@" argument then
              Error "response-file arguments must be expanded and verified before edition validation"
            else check rest in
      check rest
let rust = make ~backend:"rust" ~program:"rustc" ~arguments:["--version"; "--verbose"]
    ~parse:(fun output ->
        let release = String.split_on_char '\n' output |> List.find_map (fun line ->
            if String.starts_with ~prefix:"release: " line then Some (String.trim (String.sub line 9 (String.length line - 9))) else None) in
        match release with Some release -> stable release | None -> Error "rustc verbose output has no release field")
  |> with_edition_verifier rust_edition
