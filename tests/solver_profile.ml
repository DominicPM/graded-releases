(* The checked-in solvers against the command-line export of their profiles. *)

module J = Graded_wire.Json

let solvers = "../src/automation/solvers"

(* Where an update writes the solvers: GRADED_EXPORT_DIRECTORY when set,
   else the checked-in directory. *)
let update_directory () = match Sys.getenv_opt "GRADED_EXPORT_DIRECTORY" with
  | Some written when written <> "" -> written
  | _ -> solvers

let read path = try In_channel.with_open_bin path In_channel.input_all with Sys_error _ -> ""

let assumptions texts =
  String.concat "" (List.map (fun text ->
      if String.contains text '\n' then failwith ("an external assumption spans lines: " ^ text);
      text ^ "\n") texts)

(* An update replaces a file whole or not at all, so an interrupted one
   leaves the checked-in export it found, never half of the new one. *)
let write path contents =
  let temporary = Filename.temp_file ~temp_dir:(Filename.dirname path) ".export-" ".tmp" in
  match Out_channel.with_open_bin temporary (fun channel -> output_string channel contents) with
  | () -> Sys.rename temporary path
  | exception fault ->
      let backtrace = Printexc.get_raw_backtrace () in
      (try Sys.remove temporary with Sys_error _ -> ());
      Printexc.raise_with_backtrace fault backtrace

(* The command that regenerates a role's export, whichever test owns it. *)
let regeneration role = Printf.sprintf "make regenerate-exports EXPORT=%s" role

let compare role files =
  List.iter (fun (extension, contents) ->
      if Sys.getenv_opt "GRADED_UPDATE_EXPECTED" = Some "1" then
        write (Filename.concat (update_directory ()) (role ^ extension)) contents
      else
        let path = Filename.concat solvers (role ^ extension) in
        Check.check (Printf.sprintf "%s is not the current export of the library; regenerate it with: %s"
                       path (regeneration role)) (read path = contents)) files

let rec remove path = match (Unix.lstat path).Unix.st_kind with
  | Unix.S_DIR -> Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path); Unix.rmdir path
  | _ -> Sys.remove path

(* Exports a killed run left in the temporary directory are removed once
   they are a day old, long after any run still using one has finished. *)
let sweep_abandoned () =
  let directory = Filename.get_temp_dir_name () in
  let day = 24. *. 3600. in
  Array.iter (fun name ->
      if String.starts_with ~prefix:"graded-solver-" name then
        let path = Filename.concat directory name in
        try if Unix.time () -. (Unix.lstat path).Unix.st_mtime > day then remove path
        with Unix.Unix_error _ | Sys_error _ -> ())
    (try Sys.readdir directory with Sys_error _ -> [||])

(* The OCaml target's implementation, interface and external assumptions,
   published by this build's command beside the test executables into a
   fresh directory that is removed afterwards. *)
let export role =
  sweep_abandoned ();
  let program = Filename.concat (Filename.dirname Sys.executable_name) "../bin/graded_cli.exe" in
  let directory = Filename.temp_dir "graded-solver-" "" in
  let output = Filename.concat directory "export" in
  Fun.protect ~finally:(fun () -> remove directory) (fun () ->
      let arguments = ["export"; "generate"; "--root"; "../src/mathematics";
                       "--profile"; Filename.concat solvers ("profiles/" ^ role ^ ".toml"); "--output"; output;
                       "--external-contract"; "--no-validate"; "--artefacts"; "cache"] in
      flush_all ();
      let child = Unix.create_process program (Array.of_list (program :: arguments)) Unix.stdin Unix.stdout Unix.stderr in
      (match snd (Unix.waitpid [] child) with
       | Unix.WEXITED 0 -> ()
       | Unix.WEXITED code -> failwith (Printf.sprintf "the export of %s exited with status %d" role code)
       | Unix.WSIGNALED signal | Unix.WSTOPPED signal ->
           failwith (Printf.sprintf "the export of %s stopped on signal %d" role signal));
      let file relative = In_channel.with_open_bin (Filename.concat output relative) In_channel.input_all in
      (* The manifest's limits are the publisher's. *)
      let targets = J.members ~max_bytes:(64 * 1024 * 1024) ~max_nodes:max_int ["targets"]
          (file "graded-manifest.json") in
      let target = List.find (fun target -> J.field "name" J.as_string target = "ocaml")
          (J.as_array (List.assoc "targets" targets)) in
      let external_assumptions = J.member "generation" target |> J.member "candidate"
                                 |> J.field "externalAssumptions" (J.elements J.as_string) in
      [".ml", file ("ocaml/" ^ role ^ ".ml"); ".mli", file ("ocaml/" ^ role ^ ".mli");
       ".assumptions", assumptions external_assumptions]
      @ (let table = Filename.concat output ("ocaml/" ^ role ^ ".equations") in
         if Sys.file_exists table then [".equations", In_channel.with_open_bin table In_channel.input_all] else []))

let check role = compare role (export role)
