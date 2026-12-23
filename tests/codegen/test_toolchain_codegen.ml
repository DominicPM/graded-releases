open Graded
open Graded_codegen
open Check
module J = Graded_wire.Json
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let has code problems = List.exists (fun problem -> problem.Problem.code = code) problems
(* Every prefix of some output, the empty one and the whole included: what
   a run a timeout ends may have written of it. *)
let prefixes output = List.init (String.length output + 1) (fun length -> String.sub output 0 length)
let fixture = {|theory CompilerExample where
data flag = Off | On
def identity : flag → flag where
  identity value = value
|}
let theory = (Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "CompilerExample" fixture).theory
let write path text = Out_channel.with_open_bin path (fun output -> output_string output text)
let script path text = write path ("#!/bin/sh\n" ^ text); Unix.chmod path 0o700
let rec remove path = match (Unix.lstat path).st_kind with
  | Unix.S_DIR -> Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path); Unix.rmdir path
  | _ -> Unix.unlink path
let temporary action =
  let path = Filename.temp_file "graded-entrypoint-" "" in
  Sys.remove path; Unix.mkdir path 0o700;
  Fun.protect ~finally:(fun () -> remove path) (fun () -> action (Unix.realpath path))
let stable = {|if [ "$1" = "--version" ]; then
  printf 'rustc 1.92.0 (test)\nrelease: 1.92.0\n'
else
  printf 'built with selected arguments\n'
fi
|}
let target profile =
  let configuration = chosen (Profile.parse (Source.make ~uri:"memory:///compiler.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["CompilerExample"]
roots = ["CompilerExample.identity"]
[targets.test]
profile = %S
|} profile))) in
  List.hd configuration.targets
let generation registry target =
  let plan = Plan.build ~registry ~profile:target.Profile.profile ~contexts:[theory] theory ["CompilerExample.identity"] in
  let generated = Generation.build ~registry ~target theory plan in
  if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.problems));
  generated
let staged directory generation =
  let candidate = Option.get generation.Generation.candidate in
  List.iter (fun (artifact : Native.artifact) -> write (Filename.concat directory artifact.path) artifact.contents) candidate.artifacts;
  Unix.mkdir (Filename.concat directory ".graded-build") 0o700
let rust_edition ~control ~edition ~arguments =
  Toolchain.verify_edition ~control Toolchain.rust ~edition ~arguments
  |> Result.map_error (fun problems -> String.concat "; " (List.map Problem.text problems))
let changed_between ?(seconds = 30.) ?(verifier = Some rust_edition) ?(commands = Fun.id) ~before_build compiler directory =
  let module Native = struct
    include Rust_functional
    let mapping_support ~control _ entry =
      Mapping_consumption.require_external_entries ~control ~backend:"entrypoint-test" ~consumer:"test generator" [entry]
    let build settings ~directory ~includes ~edition artifacts =
      before_build ();
      Result.map commands (build settings ~directory ~includes ~edition artifacts)
  end in
  let module Backend = struct
    type settings = Rust_backend.settings
    let id = "entrypoint-test"
    let profiles = [Compatibility.make ~id:"entrypoint-test-v1" ~backend:id ~semantic_model:None
        ~edition:(Some "2024") ~minimum:"1.92" ~capabilities:Compatibility.rust.capabilities]
    let toolchain = Toolchain.make ~backend:id ~program:compiler ~arguments:["--version"]
        ~parse:(fun _ -> Ok (Compatibility.version "1.92"))
      |> fun driver -> Option.fold ~none:driver ~some:(fun verify -> Toolchain.with_edition_verifier verify driver) verifier
    let settings ~profile:_ _ = Ok Rust_backend.defaults
    let requirements ~profile:_ _ = []
    let reserved = Rust_backend.reserved
    let unsigned_capacity ~profile:_ ~storage_bits:_ = None
    let document _ ~linker doc = Doc_ir.markdown ~target_language:"rust" ~linker doc
    let generator = Some (module Native : Generator.S with type settings = settings)
  end in
  let registry = Graded_codegen.Backend.register Graded_codegen.Backend.defaults (module Backend) in
  let target = target "entrypoint-test-v1" in
  let generated = generation registry target in
  staged directory generated;
  Native_validation.run ~seconds ~registry ~target ~directory generated

let () =
  run "stable multicall invocation preserves configured command and entrypoint scope" (fun () -> temporary (fun directory ->
      let shim = Filename.concat directory "shim" and compiler = Filename.concat directory "rustc" in
      script shim ("test \"${0##*/}\" = rustc || exit 19\n" ^ stable);
      Unix.symlink "shim" compiler;
      let configured_command = Filename.concat directory "./rustc" in
      let observation = chosen (Toolchain.probe ~program:configured_command Toolchain.rust Compatibility.rust) in
      check "version probe retains argv0 while snapshot follows the actual file"
        (observation.configured_command = configured_command && observation.invocation = compiler && observation.executable = shim);
      check "stable observed entrypoint does not become a proof claim"
        (observation.compatible && observation.entrypoint_unchanged && J.member "certified" (Toolchain.json observation) = J.Bool false);
      let snapshot = J.member "entrypointBefore" (Toolchain.json observation) in
      check "wrapper snapshot scope is explicit"
        (J.member "scope" snapshot = J.String "observed-entrypoint-snapshot"
         && J.member "delegatedCompilerObserved" snapshot = J.Bool false
         && J.member "executedBytesAttested" snapshot = J.Bool false);
      let target = target Compatibility.rust.id in
      let generated = generation Backend.defaults target in staged directory generated;
      let result = Native_validation.run ~compiler:configured_command ~registry:Backend.defaults ~target ~directory generated in
      check "stable entrypoint is reused at the actual build command"
        (result.validated && List.for_all (fun (execution : Native_validation.execution) ->
            execution.invocation = compiler && execution.attempted && execution.succeeded
            && execution.entrypoint_unchanged) result.executions)));
  run "replacement during a successful version probe retains but invalidates its observation" (fun () -> temporary (fun directory ->
      let compiler = Filename.concat directory "compiler" in
      script (compiler ^ ".next") stable;
      script compiler {|printf 'rustc 1.92.0 (old)\nrelease: 1.92.0\n'
mv "$0.next" "$0"
|};
      let observation = chosen (Toolchain.probe ~program:compiler Toolchain.rust Compatibility.rust) in
      check "reported version compatibility remains separate from entrypoint usability"
        (observation.version_compatible && not observation.compatible && not observation.entrypoint_unchanged
         && has Problem.CompilerChanged observation.problems);
      check "raw successful probe output survives snapshot refusal"
        (observation.output = "rustc 1.92.0 (old)\nrelease: 1.92.0\n" && Option.is_some observation.entrypoint_after)));
  run "symlink replacement between probe and build prevents the command from starting" (fun () -> temporary (fun directory ->
      let compiler = Filename.concat directory "compiler" in
      script (Filename.concat directory "old") stable;
      script (Filename.concat directory "new") "printf 'unprobed compiler ran\\n'\n";
      Unix.symlink "old" compiler;
      let result = changed_between compiler directory ~before_build:(fun () -> Unix.unlink compiler; Unix.symlink "new" compiler) in
      check "unprobed entrypoint cannot retain native validation"
        (not result.validated && has Problem.CompilerChanged result.problems);
      check "the attempted command keeps both old observation and new preflight snapshot"
        (match result.toolchain, result.executions with
         | Some observation, [execution] -> not execution.attempted && not execution.entrypoint_unchanged
             && (Option.get execution.entrypoint_before).path <> observation.entrypoint_before.path
         | _ -> false)));
  run "in-place replacement between probe and build is detected despite the same path" (fun () -> temporary (fun directory ->
      let compiler = Filename.concat directory "compiler" in
      script compiler stable;
      let result = changed_between compiler directory ~before_build:(fun () -> script compiler (stable ^ "# replaced\n")) in
      check "content replacement invalidates the observation"
        (not result.validated && has Problem.CompilerChanged result.problems);
      check "same-path snapshots retain distinct content digests"
        (match result.toolchain, result.executions with
         | Some observation, [execution] -> let actual = Option.get execution.entrypoint_before in
             actual.path = observation.executable && actual.digest <> observation.entrypoint_before.digest
         | _ -> false)));
  run "a successful compiler command that mutates itself retains its completed output" (fun () -> temporary (fun directory ->
      let compiler = Filename.concat directory "compiler" in
      script compiler {|if [ "$1" = "-version" ]; then printf '5.5.1\n'; exit 0; fi
printf 'first unit completed\n'
printf '\377'
printf '\n# changed during compilation\n' >> "$0"
|};
      let target = target Compatibility.ocaml.id in
      let generated = generation Backend.defaults target in
      staged directory generated;
      let result = Native_validation.run ~compiler ~registry:Backend.defaults ~target ~directory generated in
      check "changed snapshot prevents validation and stops the second OCaml command"
        (not result.validated && has Problem.CompilerChanged result.problems && List.length result.executions = 1);
      check "process success and exact malformed output survive the later refusal"
        (match result.executions with [execution] -> execution.attempted && execution.succeeded
             && not execution.entrypoint_unchanged && execution.output = "first unit completed\n\255"
         | _ -> false)));
  run "snapshot work observes request cancellation and resource bounds" (fun () -> temporary (fun directory ->
      let compiler = Filename.concat directory "compiler" in script compiler stable;
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      check "resource exhaustion is not reported as changed compiler"
        (try ignore (Compiler_identity.capture ~control compiler); false with Search_control.Resource_limit _ -> true);
      let stop = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !stop)} in
      stop := true;
      check "cancellation propagates without a completed failure record"
        (try ignore (Compiler_identity.capture ~control compiler); false with Search_control.Cancelled -> true)));
  run "oversized entrypoints fail before unbounded fingerprint allocation" (fun () -> temporary (fun directory ->
      let compiler = Filename.concat directory "oversized" in
      let descriptor = Unix.openfile compiler [Unix.O_WRONLY; Unix.O_CREAT; Unix.O_EXCL] 0o700 in
      Fun.protect ~finally:(fun () -> Unix.close descriptor) (fun () ->
          Unix.LargeFile.ftruncate descriptor (Int64.of_int (257 * 1024 * 1024)));
      check "snapshot byte cap has an explicit ordinary diagnosis"
        (match Compiler_identity.capture compiler with Error problems -> has Problem.CompilerIdentity problems | Ok _ -> false)));
  run "a profile edition cannot substitute for a driver-owned command check" (fun () -> temporary (fun directory ->
      let compiler = Filename.concat directory "compiler" in script compiler stable;
      let result = changed_between ~verifier:None ~before_build:(fun () -> ()) compiler directory in
      check "unverified edition selection refuses native validation before commands"
        (not result.validated && not result.edition_checked && result.executions = []
         && has Problem.CompilerEdition result.problems)));
  run "edition command selection is verified for every planned unit" (fun () ->
      let cases = [
        "omitted selector", (fun (command : Native.command) -> {command with arguments = List.tl command.arguments});
        "mismatched selector", (fun command -> {command with arguments = "--edition=2021" :: List.tl command.arguments});
        "conflicting selector", (fun command -> {command with arguments = command.arguments @ ["--edition=2021"]});
        "unobserved response file", (fun command -> {command with arguments = command.arguments @ ["@options.rsp"]})] in
      List.iter (fun (name, change) -> temporary (fun directory ->
          let compiler = Filename.concat directory "compiler" in script compiler stable;
          let commands = function [command] -> let changed : Native.command = change command in
              [command; {changed with description = "second unit"}; {command with description = "third unit"}]
            | _ -> assert false in
          let result = changed_between ~commands ~before_build:(fun () -> ()) compiler directory in
          check (name ^ " is refused before any compiler execution")
            (not result.validated && not result.edition_checked && result.executions = []
             && has Problem.CompilerEdition result.problems);
          check (name ^ " retains the actual command's description") (List.exists (fun problem ->
              String.starts_with ~prefix:"second unit: " problem.Problem.message) result.problems);
          check (name ^ " retains planned argv and partial selection-check state")
            (match result.edition_checks with [first; second; third] ->
                 first.status = Native_validation.Accepted && second.status = Native_validation.Refused
                 && third.status = Native_validation.Not_checked && second.arguments <> []
                 && J.member "editionChecks" (Native_validation.json result) <> J.Null
             | _ -> false))) cases);
  run "a third backend supplies edition policy without frontend dispatch" (fun () -> temporary (fun directory ->
      let compiler = Filename.concat directory "compiler" in script compiler stable;
      let result = changed_between ~before_build:(fun () -> ()) compiler directory in
      check "checked selector and compiler acceptance produce edition validation"
        (result.validated && result.edition_checked && List.length result.executions = 1
         && match result.edition_checks with [check] -> check.status = Native_validation.Accepted | _ -> false);
      check "validation scope remains command selection rather than semantic proof"
        (J.member "editionCheckScope" (Native_validation.json result) = J.String "driver-command-selection-and-compiler-acceptance"
         && J.member "certified" (Native_validation.json result) = J.Bool false)));
  run "driver edition grammar supports an explicit split selector" (fun () ->
      check "matching split selector is accepted by its driver"
        (Toolchain.verify_edition Toolchain.rust ~edition:"2024" ~arguments:["--edition"; "2024"; "example.rs"] = Ok ()));
  run "a valid selector cannot substitute for compiler acceptance" (fun () -> temporary (fun directory ->
      let compiler = Filename.concat directory "compiler" in
      script compiler {|if [ "$1" = "--version" ]; then
  printf 'release: 1.92.0\n'
else
  printf 'selected syntax refused\n'
  exit 19
fi
|};
      let result = changed_between ~before_build:(fun () -> ()) compiler directory in
      check "an accepted argument check retains the compiler refusal without granting edition validation"
        (not result.validated && not result.edition_checked
         && has Problem.CompilerBuild result.problems
         && match result.edition_checks, result.executions with
           | [check], [execution] -> check.status = Native_validation.Accepted
               && execution.attempted && not execution.succeeded && execution.output = "selected syntax refused\n"
               && execution.process_status = Some (Unix.WEXITED 19) && execution.refusal = None
           | _ -> false)));
  run "edition check callbacks and request bounds propagate unchanged" (fun () ->
      let driver = Toolchain.make ~backend:"callback" ~program:"unused" ~arguments:[]
          ~parse:(fun _ -> Ok (Compatibility.version "1.0"))
        |> Toolchain.with_edition_verifier (fun ~control:_ ~edition:_ ~arguments:_ -> failwith "edition callback") in
      check "callback failures are not recast as edition rejection"
        (try ignore (Toolchain.verify_edition driver ~edition:"next" ~arguments:[]); false
         with Failure message -> message = "edition callback");
      let control = Search_control.start {Search_control.default with max_steps = 1} in
      check "edition work shares the invocation budget"
        (try ignore (Toolchain.verify_edition ~control Toolchain.rust ~edition:"2024" ~arguments:["--edition=2024"]); false
         with Search_control.Resource_limit _ -> true));
  run "a timed-out version probe retains bytes and its post-probe snapshot refusal" (fun () -> temporary (fun directory ->
      let compiler = Filename.concat directory "compiler" in
      script (compiler ^ ".next") stable;
      script compiler {|printf 'probe prefix\377\n'
mv "$0.next" "$0"
while :; do :; done
|};
      (* The probe computes until its second of processor time is spent.
         What is checked is what holds whenever the limit fires: whatever
         prefix was read survives byte for byte, and a replacement that
         happened is observed. *)
      match Toolchain.probe ~seconds:1. ~program:compiler Toolchain.rust Compatibility.rust with
      | Ok _ -> check "timeout cannot fabricate an observed compiler version" false
      | Error problems ->
          let replaced = not (Sys.file_exists (compiler ^ ".next")) in
          check "probe timeout and any observed replacement both survive"
            (has Problem.CompilerTimeout problems && (not replaced || has Problem.CompilerChanged problems));
          check "the captured probe prefix retains malformed bytes losslessly" (List.exists (fun problem ->
              problem.Problem.code = Problem.CompilerTimeout
              && List.exists (fun prefix -> String.ends_with ~suffix:(Compiler_output.diagnostic prefix) problem.message)
                   (prefixes "probe prefix\255\n")) problems)));
  run "an overflowing version probe retains its bounded raw prefix" (fun () -> temporary (fun directory ->
      let compiler = Filename.concat directory "compiler" in
      script compiler {|printf '\377'
i=0; while [ "$i" -lt 64 ]; do printf '%2048s' ''; i=$((i+1)); done
|};
      match Toolchain.probe ~program:compiler Toolchain.rust Compatibility.rust with
      | Ok _ -> check "overflow cannot fabricate an observed compiler version" false
      | Error problems ->
          let prefix = "\255" ^ String.make 65_535 ' ' in
          check "the refusal preserves exactly the probe's capped byte prefix" (List.exists (fun problem ->
              problem.Problem.code = Problem.CompilerOutput
              && String.ends_with ~suffix:(Compiler_output.diagnostic prefix) problem.message) problems)));
  run "native timeout retains a partial execution and skips later commands" (fun () -> temporary (fun directory ->
      let compiler = Filename.concat directory "compiler" in
      script compiler {|if [ "$1" = "--version" ]; then
  printf 'release: 1.92.0\n'
else
  printf 'build prefix\377\n'
  while :; do :; done
fi
|};
      let commands = function [command] -> [command; {command with Native.description = "second unit"}] | _ -> assert false in
      (* The build computes until its second of processor time is spent,
         and the limit is reported, nothing later runs, and the execution
         keeps exactly the bytes read before it. The limit is the version
         probe's too, which a slow start might exhaust before any build. *)
      let result = changed_between ~seconds:1. ~commands ~before_build:(fun () -> ()) compiler directory in
      let read = match result.executions with [execution] -> Some execution.output | _ -> None in
      check "timeout is a recorded unsuccessful execution with an unchanged observed entrypoint"
        (not result.validated && not result.edition_checked && has Problem.CompilerTimeout result.problems
         && match result.executions with
            | [] -> true
            | [execution] ->
              execution.attempted && not execution.succeeded && execution.entrypoint_unchanged
              && execution.refusal = Some Graded_host.Process_run.Timeout
              && List.mem execution.output (prefixes "build prefix\255\n")
            | _ -> false);
      let hex bytes = String.concat "" (List.map (fun c -> Printf.sprintf "%02x" (Char.code c)) (List.of_seq (String.to_seq bytes))) in
      check "the JSON distinguishes a partial raw prefix from completed output"
        (match J.member "executions" (Native_validation.json result), read with
         | J.Array [], None -> true
         | J.Array [execution], Some output -> J.member "outputComplete" execution = J.Bool false
             && J.member "refusalReason" execution = J.String "timeout"
             && J.member "outputBytesHex" execution = J.String (hex output)
         | _ -> false)));
  run "a build ended by a signal is reported by the signal's name and the operating system's number" (fun () -> temporary (fun directory ->
      let compiler = Filename.concat directory "compiler" in
      script compiler {|if [ "$1" = "--version" ]; then
  printf 'release: 1.92.0\n'
else
  kill -KILL $$
fi
|};
      let result = changed_between ~before_build:(fun () -> ()) compiler directory in
      check "the execution is unsuccessful"
        (not result.validated && List.exists (fun (execution : Native_validation.execution) -> not execution.succeeded) result.executions);
      check "the JSON names SIGKILL and gives number 9, not OCaml's negative encoding"
        (match J.member "executions" (Native_validation.json result) with
         | J.Array [execution] ->
             J.member "processStatus" execution = J.Object ["kind", J.String "signal"; "value", J.integer 9;
                                                            "signal", J.String "SIGKILL"]
         | _ -> false);
      check "a problem names the signal"
        (List.exists (fun problem -> contains (Problem.text problem) "SIGKILL") result.problems)));
  run "native overflow retains its capped bytes and structured refusal" (fun () -> temporary (fun directory ->
      let compiler = Filename.concat directory "compiler" in
      script compiler {|if [ "$1" = "--version" ]; then
  printf 'release: 1.92.0\n'
else
  printf '\377'
  i=0; while [ "$i" -lt 128 ]; do printf '%2048s' ''; i=$((i+1)); done
fi
|};
      let result = changed_between ~before_build:(fun () -> ()) compiler directory in
      check "overflow refuses validation while preserving the exact bounded output prefix"
        (not result.validated && has Problem.CompilerOutput result.problems
         && match result.executions with [execution] ->
              execution.refusal = Some Graded_host.Process_run.Output_limit
              && execution.output = "\255" ^ String.make 131_071 ' '
            | _ -> false)));
  run "installed Rust entrypoint remains usable without claiming delegated attestation" (fun () ->
      begin
        let observation = chosen (Toolchain.probe Toolchain.rust Compatibility.rust) in
        check "real version meets its profile and observed snapshots agree" (observation.compatible && observation.entrypoint_unchanged);
        check "reported edition is selected but not tested by probing"
          (J.member "edition" (Toolchain.json observation) = J.String "2024"
           && J.member "editionChecked" (Toolchain.json observation) = J.Bool false);
        temporary (fun directory ->
          let target = target Compatibility.rust.id in
          let generated = generation Backend.defaults target in staged directory generated;
          let result = Native_validation.run ~registry:Backend.defaults ~target ~directory generated in
          check "real native compiler succeeds with observed snapshots around its build"
            (result.validated && List.for_all (fun (execution : Native_validation.execution) ->
                execution.attempted && execution.succeeded && execution.entrypoint_unchanged) result.executions);
          check "native compiler acceptance carries no kernel certification"
            (J.member "certified" (Native_validation.json result) = J.Bool false))
      end);
  finish ()
