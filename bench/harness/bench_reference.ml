(** External reference solvers, run as child processes. *)
module Json = Graded_wire.Json

type language = Dimacs | Smtlib

let on_path name =
  String.split_on_char ':' (Option.value ~default:"" (Sys.getenv_opt "PATH"))
  |> List.exists (fun directory -> directory <> "" && Sys.file_exists (Filename.concat directory name))

let available = function
  | "z3" as name -> on_path name
  | _ -> false

let command ~solver ~language ~timeout = match solver, language with
  | "z3", Dimacs -> ["z3"; "-dimacs"; Printf.sprintf "-T:%d" (int_of_float (Float.ceil timeout))]
  | "z3", Smtlib -> ["z3"; "-smt2"; Printf.sprintf "-T:%d" (int_of_float (Float.ceil timeout))]
  | _ -> invalid_arg ("Bench_reference: unsupported reference solver " ^ solver)

let answer_of_line line = match String.trim line with
  | "s SATISFIABLE" | "sat" -> Some "sat"
  | "s UNSATISFIABLE" | "unsat" -> Some "unsat"
  | "s UNKNOWN" | "unknown" | "timeout" -> Some "unknown"
  | _ -> None

let run ~solver ~language ~timeout ~path =
  let arguments = command ~solver ~language ~timeout @ [path] in
  let started = Unix.gettimeofday () in
  let output = Unix.open_process_args_in (List.hd arguments) (Array.of_list arguments) in
  let lines = In_channel.input_lines output in
  ignore (Unix.close_process_in output);
  let seconds = Unix.gettimeofday () -. started in
  let answer = Option.value ~default:"error" (List.find_map answer_of_line lines) in
  Json.Object ["solver", Json.String solver; "answer", Json.String answer;
               "seconds", Json.Number (Printf.sprintf "%.6g" seconds)]
