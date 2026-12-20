(** A child program runs without access to the host's kernel representation. *)
type result = { status : Unix.process_status; output : string }

exception Error of string

exception Cancelled

type refusal_reason = Timeout | Output_limit
type refusal = {reason : refusal_reason; message : string; output : string; status : Unix.process_status option}
exception Refused of refusal

type limit = Elapsed of Deadline.t | Processor of float

let elapsed deadline = Elapsed deadline

(* The elapsed safety net of a processor limit, as a multiple of it: a child
   that receives on average less than its reciprocal of a processor is taken
   as blocked. *)
let blocked_factor = 10.

let processor seconds =
  if not (Float.is_finite seconds) || seconds <= 0. then
    invalid_arg "Process_run.processor: the limit must be positive and finite";
  Processor seconds

(* Interval between two measurements of the group's processor time. *)
let measurement_interval = 0.1

let ignore_unix action = try action () with Unix.Unix_error _ -> ()

let run_recorded ?(max_output = 131_072) ?(cancelled = fun () -> false) ~limit ~description ~program ~arguments () =
  if max_output < 1 then invalid_arg (description ^ ": invalid process limits");
  let deadline, timed_out = match limit with
    | Elapsed deadline -> deadline, description ^ " timed out"
    | Processor seconds ->
        let net = blocked_factor *. seconds in
        Deadline.after net, Printf.sprintf "%s timed out after %g seconds of elapsed time without exhausting \
                                            its processor-time limit of %g seconds" description net seconds in
  (* The group's measured time can fall when an exited member is reaped from
     outside it, so the largest measurement stands. *)
  let used = ref 0. in
  let measured = ref (Deadline.start ()) in
  let exhausted pid = match limit with
    | Elapsed _ -> None
    | Processor seconds ->
        if Deadline.elapsed !measured < measurement_interval then None else begin
          measured := Deadline.start ();
          used := Float.max !used (Process_group.processor_time pid);
          if !used > seconds then
            Some (Printf.sprintf "%s exceeded its processor-time limit of %g seconds" description seconds)
          else None
        end in
  let descriptors = ref [] in
  let own descriptor = descriptors := descriptor :: !descriptors; descriptor in
  let child = ref None in
  let status = ref None in
  let completed = ref false in
  let text = Buffer.create 4096 in
  let refuse reason message = raise (Refused {reason; message; output = Buffer.contents text; status = !status}) in
  let rec reap pid =
    try snd (Unix.waitpid [] pid) with Unix.Unix_error (Unix.EINTR, _, _) -> reap pid in
  try Ok (Fun.protect ~finally:(fun () ->
      List.iter (fun descriptor -> ignore_unix (fun () -> Unix.close descriptor)) !descriptors;
      match !child with
      | Some pid when not !completed ->
          ignore_unix (fun () -> Process_group.kill pid);
          if !status = None then ignore_unix (fun () -> ignore (reap pid))
      | _ -> ()) (fun () ->
      let input = own (Unix.openfile "/dev/null" [Unix.O_RDONLY; Unix.O_CLOEXEC] 0) in
      let output, child_output = Unix.pipe ~cloexec:true () in
      ignore (own output); ignore (own child_output);
      let pid = Process_group.spawn program (Array.of_list (program :: arguments)) input child_output child_output in
      child := Some pid;
      let release descriptor =
        descriptors := List.filter ((<>) descriptor) !descriptors;
        Unix.close descriptor in
      release input;
      release child_output;
      Unix.set_nonblock output;
      let buffer = Bytes.create 4096 in
      let eof = ref false in
      while not !eof || !status = None do
        if cancelled () then raise Cancelled;
        Option.iter (refuse Timeout) (exhausted pid);
        if Deadline.expired deadline then refuse Timeout timed_out;
        let readable, _, _ = try Unix.select (if !eof then [] else [output]) [] [] (Float.min (Deadline.remaining deadline) 0.05)
          with Unix.Unix_error (Unix.EINTR, _, _) -> [], [], [] in
        if readable <> [] then (
          let count = try Unix.read output buffer 0 (Bytes.length buffer)
            with Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK | Unix.EINTR), _, _) -> -1 in
          if count = 0 then eof := true
          else if count > 0 then (
            if Buffer.length text > max_output - count then begin
              Buffer.add_subbytes text buffer 0 (max_output - Buffer.length text);
              refuse Output_limit (Printf.sprintf "%s exceeded its output limit of %d bytes" description max_output)
            end;
            Buffer.add_subbytes text buffer 0 count));
        (* Keep the group leader unreaped until its output is closed. Otherwise
           its numeric process-group ID can be recycled before refusal cleanup. *)
        if !eof && !status = None then (
          let finished, code = try Unix.waitpid [Unix.WNOHANG] pid
            with Unix.Unix_error (Unix.EINTR, _, _) -> 0, Unix.WEXITED 0 in
          if finished <> 0 then status := Some code)
      done;
      completed := true;
      {status = Option.get !status; output = Buffer.contents text}))
  with Refused refusal -> Error refusal

let run ?max_output ?cancelled ~limit ~description ~program ~arguments () =
  match run_recorded ?max_output ?cancelled ~limit ~description ~program ~arguments () with
  | Ok result -> result
  | Error refusal -> raise (Error refusal.message)
