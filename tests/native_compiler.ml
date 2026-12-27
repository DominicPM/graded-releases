open Graded_codegen

let probe variable driver profile =
  let program = Sys.getenv_opt variable in
  match Toolchain.probe ?program driver profile with
  | Error problems ->
      failwith (String.concat "\n" (List.map Problem.text problems))
  | Ok observation when not observation.compatible ->
      failwith ("native compiler is incompatible with " ^ profile.Compatibility.id ^ ":\n" ^ Toolchain.text observation)
  | Ok observation -> observation.invocation

let ocaml = let compiler = lazy (probe "GRADED_OCAMLC" Toolchain.ocaml Compatibility.ocaml) in
  fun () -> Lazy.force compiler
let ocaml_native () = Filename.concat (Filename.dirname (ocaml ())) "ocamlopt"
let rust = let compiler = lazy (probe "GRADED_RUSTC" Toolchain.rust Compatibility.rust) in
  fun () -> Lazy.force compiler

(* The standard output of a helper tool the native tests cannot run without. *)
let required ~needed_for program arguments =
  let missing detail =
    failwith (Printf.sprintf "%s is required for %s, and `%s %s` failed:\n%s" program needed_for program
                (String.concat " " arguments) detail) in
  match Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 30.)
          ~description:(program ^ " probe") ~program ~arguments () with
  | { status = Unix.WEXITED 0; output } -> String.trim output
  | { output; _ } -> missing output
  | exception Graded_host.Process_run.Error message -> missing message
  | exception Unix.Unix_error (error, _, _) -> missing (Unix.error_message error)

let cargo = let tool = lazy (ignore (required ~needed_for:"the exact-arithmetic Rust runtime" "cargo" ["--version"]); "cargo") in
  fun () -> Lazy.force tool

let zarith = let directory = lazy (required ~needed_for:"the exact-arithmetic OCaml clients" "ocamlfind" ["query"; "zarith"]) in
  fun () -> Lazy.force directory

let ocamlformat = let tool = lazy (ignore (required ~needed_for:"the layout of generated OCaml" "ocamlformat" ["--version"]);
                                   "ocamlformat") in
  fun () -> Lazy.force tool

let rustfmt = let tool = lazy (ignore (required ~needed_for:"the layout of generated Rust" "rustfmt" ["--version"]);
                               "rustfmt") in
  fun () -> Lazy.force tool
