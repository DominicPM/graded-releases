(** The generated program owns parsing, search, certification and formatting. *)
module Program = Smt_solve.Generated

let synopsis = "graded_cli sat [--steps N] [--lrat FILE] INPUT.cnf"

let write_proof path bytes =
  let flags = [Open_wronly; Open_creat; Open_excl; Open_binary] in
  Out_channel.with_open_gen flags 0o666 path (fun channel ->
      List.iter (fun n -> output_byte channel (Graded_rational.natural_slot n))
        (Program.Data.Bytes.Basic.to_list bytes);
      flush channel)

let run () =
  let steps = ref 1_000_000_000 and proof = ref None in
  let extra = [
    "--steps", Arg.Int (fun n ->
        if n < 1 then raise (Runtime_options.Usage "--steps must be positive");
        steps := n),
    "N Maximum number of CDCL steps (default 1000000000)";
    "--lrat", Arg.String (fun path -> proof := Some path),
    "FILE Write a refutation to a new file if the problem is unsatisfiable"] in
  let _, arguments = Runtime_options.parse ~extra ~usage:synopsis () in
  let path = match arguments with
    | ["sat"; path] -> path
    | _ -> raise (Runtime_options.Usage "sat takes one DIMACS file") in
  try
    let contents = In_channel.with_open_bin path In_channel.input_all in
    Solver_control.unbudgeted (fun () ->
        let input = Smt_solve.bytes_of contents in
        let status, refutation =
          Program.run (Graded_rational.natural_of_small !steps) input in
        let report () =
          print_string (Smt_solve.text_of (Program.Data.Bytes.Basic.to_list status));
          flush stdout;
          0 in
        match !proof, refutation with
        | Some file, Some bytes ->
            if Program.check_refutation input bytes then (write_proof file bytes; report ())
            else begin
              prerr_endline "sat: the LRAT checker rejected the generated proof";
              print_endline "s UNKNOWN";
              1
            end
        | _ -> report ())
  with Sys_error reason -> prerr_endline ("sat: " ^ reason); 1
