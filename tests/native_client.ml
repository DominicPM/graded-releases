(* Generated candidates compiled with a client program and run. *)
open Graded_codegen

(* A generous limit on processor time per compiler or client, which a loaded
   machine cannot exhaust; only runaway work does. *)
let limit = Graded_host.Process_run.processor 120.

let write path text =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out_noerr channel) (fun () -> output_string channel text)

(* Run a program to completion, returning its output. *)
let output description program arguments =
  let result = Graded_host.Process_run.run ~limit ~description ~program ~arguments () in
  if result.status <> Unix.WEXITED 0 then
    failwith (Printf.sprintf "%s failed: %s %s\n%s" description program (String.concat " " arguments) result.output);
  result.output

let execute description program arguments = ignore (output description program arguments)

(* A client's run is an assertion: the client's own assertions check what
   the generated code computed, and it exits successfully only when they all
   hold. Its output, which says which one failed, is reported with it. *)
let run_client description executable =
  let result = Graded_host.Process_run.run ~limit ~description ~program:executable ~arguments:[] () in
  let held = result.status = Unix.WEXITED 0 in
  Check.check (if held then description ^ ": the client's assertions hold"
               else Printf.sprintf "%s: the client's assertions hold, but it failed with\n%s" description result.output)
    held;
  if held then Some result.output else None

(* Run [build] in a fresh private directory holding the candidate's
   artifacts, and remove the directory afterwards. *)
let in_directory prefix (candidate : Native.candidate) build =
  Scratch.within prefix (fun directory ->
    List.iter (fun (artifact : Native.artifact) ->
        write (Filename.concat directory artifact.path) artifact.contents) candidate.artifacts;
    build directory)

let artifact role (candidate : Native.candidate) =
  List.find (fun (artifact : Native.artifact) -> artifact.role = role) candidate.artifacts

let rust ?(external_client = false) ~client candidate =
  in_directory "graded-native-rust-" candidate (fun directory ->
      let execute = execute "native Rust client" in
      let path = Filename.concat directory "client.rs" in
      let source = artifact Source candidate in
      let arguments = if external_client then begin
          let library = Filename.concat directory "libgenerated.rlib" in
          execute (Native_compiler.rust ()) ["--edition=2024"; "--crate-type=rlib"; "--crate-name=generated";
            Filename.concat directory source.path; "-o"; library];
          write path ("extern crate generated;\nuse generated::*;\n" ^ client);
          ["--extern"; "generated=" ^ library]
        end else begin
          write path (Printf.sprintf "include!(%S);\n" source.path ^ client);
          []
        end in
      let executable = Filename.concat directory "client" in
      execute (Native_compiler.rust ()) (["--edition=2024"; path; "-o"; executable] @ arguments);
      ignore (run_client "native Rust client" executable))

let ocaml ?(support = []) ~client candidate =
  in_directory "graded-native-ocaml-" candidate (fun directory ->
      let execute = execute "native OCaml client" in
      let source = artifact Source candidate and interface = artifact Interface candidate in
      let unit_name = Filename.chop_extension (Filename.basename source.path) in
      let compiler = Native_compiler.ocaml () in
      let cmi = Filename.concat directory (unit_name ^ ".cmi")
      and cmo = Filename.concat directory (unit_name ^ ".cmo") in
      let dependencies = List.map (fun (name, interface, implementation) ->
          let intf = Filename.concat directory (name ^ ".mli")
          and impl = Filename.concat directory (name ^ ".ml")
          and cmi = Filename.concat directory (name ^ ".cmi")
          and cmo = Filename.concat directory (name ^ ".cmo") in
          write intf interface; write impl implementation;
          execute compiler ["-I"; directory; "-c"; "-o"; cmi; intf];
          execute compiler ["-I"; directory; "-c"; "-o"; cmo; impl]; cmo) support in
      execute compiler ["-I"; directory; "-c"; "-o"; cmi; Filename.concat directory interface.path];
      execute compiler ["-I"; directory; "-c"; "-o"; cmo; Filename.concat directory source.path];
      let path = Filename.concat directory "client.ml" in
      write path ("open " ^ String.capitalize_ascii unit_name ^ "\n" ^ client);
      let executable = Filename.concat directory "client" in
      execute compiler (["-I"; directory; "-o"; executable] @ dependencies @ [cmo; path]);
      ignore (run_client "native OCaml client" executable))

let formatted sources =
  let artifacts = List.map (fun (path, contents) -> {Native.path; contents; role = Source}) sources in
  in_directory "graded-ocamlformat-" {artifacts; notices = []; assumptions = []; clones = []} (fun directory ->
      execute "ocamlformat" (Native_compiler.ocamlformat ())
        (["--enable-outside-detected-project"; "--profile=default"; "--inplace"]
         @ List.map (fun (path, _) -> Filename.concat directory path) sources);
      let changed = List.filter_map (fun (path, contents) ->
          let laid_out = In_channel.with_open_bin (Filename.concat directory path) In_channel.input_all in
          if laid_out = contents then None else Some (path, laid_out)) sources in
      Check.check (match changed with
          | [] -> "ocamlformat lays out every unit as it is written"
          | (first, laid_out) :: _ ->
              Printf.sprintf "ocamlformat lays out %s differently; %s as\n%s"
                (String.concat ", " (List.map fst changed)) first laid_out)
        (changed = []))

let rust_formatted text =
  in_directory "graded-rustfmt-" {artifacts = [{Native.path = "lib.rs"; contents = text; role = Source}];
                                  notices = []; assumptions = []; clones = []} (fun directory ->
      let path = Filename.concat directory "lib.rs" in
      execute "rustfmt" (Native_compiler.rustfmt ()) ["--edition"; "2024"; path];
      let laid_out = In_channel.with_open_bin path In_channel.input_all in
      Check.check_eq "rustfmt lays out the Rust as it is written" ~show:Fun.id laid_out text)

(* The shared exact-arithmetic runtime: the crate that [tests/rust_runtime]
   builds once, and the module compiled per client from its source. *)
let rec repository directory =
  if Sys.file_exists (Filename.concat directory "runtimes/ocaml/graded_rational.ml") then directory
  else let parent = Filename.dirname directory in
    if parent = directory then failwith "cannot locate the exact-arithmetic runtime sources" else repository parent

let rust_runtime () =
  let directory = Filename.concat (Unix.realpath ".") "rust_runtime" in
  if not (Sys.file_exists (Filename.concat directory "libgraded_rational.rlib")) then
    failwith "the exact-arithmetic Rust runtime is missing: run this test through dune, which builds it";
  directory

let exact_rust ?(preamble = "") ~client candidate =
  in_directory "graded-exact-rust-" candidate (fun directory ->
      let execute = execute "exact-arithmetic Rust client" in
      let runtime = rust_runtime () in
      let source = artifact Source candidate in
      let path = Filename.concat directory "client.rs" in
      write path (preamble ^ Printf.sprintf "\ninclude!(%S);\n" source.path ^ client);
      let executable = Filename.concat directory "client" in
      execute (Native_compiler.rust ())
        ["--edition=2021"; "-C"; "debug-assertions=on"; "-C"; "overflow-checks=on";
         "--extern"; "graded_rational=" ^ Filename.concat runtime "libgraded_rational.rlib";
         "-L"; "dependency=" ^ runtime; path; "-o"; executable];
      ignore (run_client "exact-arithmetic Rust client" executable))

let runtime_module name =
  let runtime = Filename.concat (repository (Unix.realpath ".")) "runtimes/ocaml" in
  let read extension = In_channel.with_open_bin (Filename.concat runtime (name ^ extension)) In_channel.input_all in
  name, read ".mli", read ".ml"

let exact_ocaml ?(support = []) ?(observe = ignore) ~client candidate =
  in_directory "graded-exact-ocaml-" candidate (fun directory ->
      let execute = execute "exact-arithmetic OCaml client" in
      let runtime = Filename.concat (repository (Unix.realpath ".")) "runtimes/ocaml" in
      let compiler = Native_compiler.ocaml_native () and zarith = Native_compiler.zarith () in
      let local name = Filename.concat directory name in
      let compile source output = execute compiler ["-I"; zarith; "-I"; directory; "-c"; source; "-o"; output] in
      (* The exact runtime charges the scoped work control by operand size. *)
      List.iter (fun name ->
          compile (Filename.concat runtime (name ^ ".mli")) (local (name ^ ".cmi"));
          compile (Filename.concat runtime (name ^ ".ml")) (local (name ^ ".cmx")))
        ["solver_control"; "graded_rational"];
      let dependencies = List.map (fun (name, interface, implementation) ->
          write (local (name ^ ".mli")) interface;
          write (local (name ^ ".ml")) implementation;
          compile (local (name ^ ".mli")) (local (name ^ ".cmi"));
          compile (local (name ^ ".ml")) (local (name ^ ".cmx"));
          local (name ^ ".cmx")) support in
      let source = artifact Source candidate and interface = artifact Interface candidate in
      let unit_name = Filename.chop_extension (Filename.basename source.path) in
      compile (local interface.path) (local (unit_name ^ ".cmi"));
      compile (local source.path) (local (unit_name ^ ".cmx"));
      write (local "client.ml") client;
      execute compiler (["-I"; zarith; "-I"; directory; Filename.concat zarith "zarith.cmxa"; local "solver_control.cmx";
                         local "graded_rational.cmx"]
                        @ dependencies @ [local (unit_name ^ ".cmx"); local "client.ml"; "-o"; local "client"]);
      Option.iter observe (run_client "exact-arithmetic OCaml client" (local "client")))
