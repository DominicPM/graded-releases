(** The generated program owns parsing, search, certification and formatting. *)
module Program = Smt_solve.Generated

let synopsis = "graded_cli sat [--steps N] [--lrat FILE] INPUT.cnf"

(* The refutation is written whole to a new file, so that a run killed while
   writing leaves no partial proof to block the next. *)
let write_proof path bytes =
  let text = Buffer.create 65536 in
  List.iter (fun n -> Buffer.add_char text (Char.chr (Graded_rational.natural_slot n)))
    (Program.Data.Bytes.Basic.to_list bytes);
  Atomic_file.write ~exclusive:true path (Buffer.contents text)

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
