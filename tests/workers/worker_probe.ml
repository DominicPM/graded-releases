(** This executable has no access to the parent process's kernel objects. *)
open Graded_worker
open Graded_wire

let () =
  let mode = if Array.length Sys.argv > 1 then Sys.argv.(1) else "proof" in
  if mode = "hang" then (while true do Unix.sleep 1 done);
  if mode = "close_input" then (Unix.close Unix.stdin; while true do Unix.sleep 1 done);
  if mode = "truncate" then (print_string "Content-Length: 100\r\n\r\n{"; flush stdout; exit 0);
  let connection = Connection.stdio () in
  Fun.protect ~finally:(fun () -> Connection.close connection) (fun () ->
      if mode = "descendant" then (
        (* A program the worker runs, which outlives it unless killed. *)
        let program = "if read line; then echo \"read $line\" >&2; else echo \"its input is empty\" >&2; fi; exec sleep 600" in
        let pid = Unix.create_process "/bin/sh" [|"/bin/sh"; "-c"; program|] Unix.stdin Unix.stdout Unix.stderr in
        Connection.send connection (Json.String (string_of_int pid));
        while true do Unix.sleep 1 done)
      else if mode = "verbose" then (
        output_string stderr (String.make (256 * 1024) 'x'); flush stderr;
        Connection.send connection (Json.Bool true))
      else (
      Printf.printf "ordinary worker output\n%!";
      let truth = Kernel.make_constant connection (Graded.Kernel_request.Logical Truth) [] in
      let theorem = Kernel.reflexivity connection [] truth in
      let description = Kernel.render_theorem connection theorem in
      if description = "" then failwith "empty theorem rendering";
      (match Kernel.inspect_theorem connection theorem with
       | {conclusion; hypotheses = []; _} ->
           (match Kernel.inspect_term connection conclusion with
            | Application_view _ -> ()
            | _ -> failwith "the conclusion of reflexivity is not an application")
       | _ -> failwith "reflexivity has a hypothesis");
      (match Kernel.inspect_term connection truth with
       | Constant_view (symbol, typ) when symbol.name = "T" ->
           (match Kernel.inspect_type connection typ with
            | Type_application_view (_, []) -> ()
            | _ -> failwith "truth is not of a nullary type")
       | _ -> failwith "truth is not described as its constant");
      Connection.send connection (Json.Object [
          "complete", Graded.Kernel_rpc.reference.encode (Kernel.theorem_reference theorem);
        ])))
