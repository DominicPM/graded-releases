(* Build the exact-arithmetic crate and its dependencies once, with the probed
   compiler, leaving each library in the current directory under a name
   without Cargo's hash, so that every client links the same compiled code and
   no client runs Cargo.  The arguments are the crate directory. *)

let limit = Graded_host.Process_run.processor 600.

let execute program arguments =
  let result = Graded_host.Process_run.run ~limit ~description:"Rust runtime build" ~program ~arguments () in
  if result.status <> Unix.WEXITED 0 then
    failwith (Printf.sprintf "%s %s failed:\n%s" program (String.concat " " arguments) result.output)

let copy source target =
  let contents = In_channel.with_open_bin source In_channel.input_all in
  Out_channel.with_open_bin target (fun channel -> Out_channel.output_string channel contents)

(* The library of [crate] that Cargo left in [directory], whose name carries a
   metadata hash. *)
let in_dependencies directory crate =
  let prefix = "lib" ^ crate ^ "-" in
  match List.filter (fun name -> String.starts_with ~prefix name && Filename.check_suffix name ".rlib")
          (Array.to_list (Sys.readdir directory)) with
  | [ name ] -> Filename.concat directory name
  | names ->
      failwith (Printf.sprintf "expected one compiled %s, found %d" crate (List.length names))

let () =
  let crate = Sys.argv.(1) in
  let manifest = Filename.concat crate "Cargo.toml" in
  let cargo = Native_compiler.cargo () and rustc = Native_compiler.rust () in
  let target = Filename.temp_file "graded-rust-runtime-" "" in
  Sys.remove target; Unix.mkdir target 0o700;
  let rec remove path = match (Unix.lstat path).Unix.st_kind with
    | Unix.S_DIR -> Array.iter (fun name -> remove (Filename.concat path name)) (Sys.readdir path); Unix.rmdir path
    | _ -> Sys.remove path in
  Fun.protect ~finally:(fun () -> remove target) (fun () ->
      (* The clients are compiled by this same compiler. *)
      Unix.putenv "RUSTC" rustc;
      (* Downloads only what the lock file names and the cache lacks. *)
      execute cargo ["fetch"; "--locked"; "--manifest-path"; manifest];
      execute cargo ["build"; "--offline"; "--locked"; "--manifest-path"; manifest; "--target-dir"; target];
      let built = Filename.concat target "debug" in
      copy (Filename.concat built "libgraded_rational.rlib") "libgraded_rational.rlib";
      List.iter (fun name -> copy (in_dependencies (Filename.concat built "deps") name) ("lib" ^ name ^ ".rlib"))
        [ "num_bigint"; "num_integer"; "num_traits" ])
