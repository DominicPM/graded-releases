(** Process ownership and transport limits are independent of kernel requests. *)
open Graded_wire

exception Error of string

exception Cancelled

type t = {
  pid : int;
  input : Unix.file_descr;
  output : Unix.file_descr;
  errors : Unix.file_descr;
  decoder : Framing.t;
  messages : string Queue.t;
  mutable queued_bytes : int;
  diagnostics : Bytes.t;
  mutable produced : int;
  mutable output_eof : bool;
  mutable errors_eof : bool;
  mutable closed : bool;
  mutable status : Unix.process_status option;
  owner : Domain.id;
}

let ignore_unix action =
  try action () with Unix.Unix_error _ -> ()

let rec reap flags pid =
  try match Unix.waitpid flags pid with
    | 0, _ -> None
    | _, status -> Some status
  with
  | Unix.Unix_error (Unix.EINTR, _, _) -> reap flags pid
  | Unix.Unix_error (Unix.ECHILD, _, _) -> None

let close ?(grace = 0.) process =
  if not process.closed then (
    if Domain.self () <> process.owner then invalid_arg "worker process belongs to another domain";
    if not (Float.is_finite grace) || grace < 0. then invalid_arg "worker grace period must be finite and non-negative";
    process.closed <- true;
    (* End of input lets a stopping worker finish; its output is discarded. *)
    ignore_unix (fun () -> Unix.close process.input);
    let limit = Deadline.after grace in
    (* The worker is left unreaped, so that its group outlives it. *)
    let exited () = try Process_group.exited process.pid with Unix.Unix_error _ -> true in
    let rec wait () = if not (exited ()) && not (Deadline.expired limit) then (Unix.sleepf 0.005; wait ()) in
    if grace > 0. then wait ();
    List.iter (fun descriptor -> ignore_unix (fun () -> Unix.close descriptor)) [process.output; process.errors];
    (* Whatever the worker started dies with it. *)
    ignore_unix (fun () -> Process_group.kill process.pid);
    process.status <- reap [] process.pid)

let status process = process.status

(** Diagnostic output is retained in a ring of this many bytes; [produced]
    counts every byte ever received, so the ring holds the final
    [min produced diagnostic_capacity] of them. *)
let diagnostic_capacity = 65536

(* Frames and pending output are each bounded by the worker protocol's
   byte limit, which the worker's own connection shares. *)
let limits = Limits.worker

let start ~program ~arguments =
  (* Every descriptor is closed exactly once: [release] forgets a descriptor
     before closing it, and failure closes only those still owned. *)
  let descriptors = ref [] and child = ref None in
  let own descriptor = descriptors := descriptor :: !descriptors; descriptor in
  let release descriptor =
    descriptors := List.filter ((<>) descriptor) !descriptors;
    Unix.close descriptor in
  let pipe () =
    let a, b = Unix.pipe ~cloexec:true () in
    own a, own b in
  try
    let child_input, input = pipe () in
    let output, child_output = pipe () in
    let errors, child_errors = pipe () in
    let pid = Process_group.spawn program (Array.of_list (program :: arguments))
        child_input child_output child_errors in
    child := Some pid;
    List.iter release [child_input; child_output; child_errors];
    List.iter Unix.set_nonblock [input; output; errors];
    {
      pid; input; output; errors; decoder = Limits.decoder limits; messages = Queue.create ();
      queued_bytes = 0; diagnostics = Bytes.create diagnostic_capacity; produced = 0;
      output_eof = false; errors_eof = false; closed = false; status = None; owner = Domain.self ();
    }
  with error ->
    let backtrace = Printexc.get_raw_backtrace () in
    List.iter (fun descriptor -> ignore_unix (fun () -> Unix.close descriptor)) !descriptors;
    Option.iter (fun pid ->
        ignore_unix (fun () -> Process_group.kill pid);
        ignore (reap [] pid)) !child;
    match error with
    | Unix.Unix_error (error, _, _) ->
        raise (Error ("the worker could not be started: " ^ String.uncapitalize_ascii (Unix.error_message error)))
    | error -> Printexc.raise_with_backtrace error backtrace


(** The retained output produced after byte [mark], oldest first. *)
let retained process mark =
  let first = max mark (process.produced - diagnostic_capacity) in
  let length = max 0 (process.produced - first) in
  let output = Bytes.create length in
  let start = first mod diagnostic_capacity in
  let before_wrap = min length (diagnostic_capacity - start) in
  Bytes.blit process.diagnostics start output 0 before_wrap;
  Bytes.blit process.diagnostics 0 output before_wrap (length - before_wrap);
  first > mark, Bytes.unsafe_to_string output

let log process =
  let truncated, text = retained process 0 in
  (if truncated then "[earlier worker output truncated]\n" else "") ^ text

let check process cancelled deadline =
  if Domain.self () <> process.owner then invalid_arg "worker process belongs to another domain";
  if process.closed then raise (Error "the worker has already stopped");
  if cancelled () then raise Cancelled;
  if Deadline.expired deadline then raise (Error "the worker did not respond in time")

let protect process action =
  try action () with
  | (Error _ | Cancelled) as error -> close process; raise error
  | Framing.Error message -> close process; raise (Error message)
  | Json.Error error -> close process; raise (Error error.message)
  | Json.Schema {path; message} -> close process; raise (Error (Json.schema_message path message))
  | Json.Unencodable message -> close process; raise (Error message)
  | Unix.Unix_error (error, operation, _) ->
      close process;
      ignore operation;
      raise (Error ("the worker could not be reached: " ^ String.uncapitalize_ascii (Unix.error_message error)))

let read process descriptor =
  let bytes = Bytes.create 8192 in
  match Unix.read descriptor bytes 0 (Bytes.length bytes) with
  | 0 ->
      if descriptor = process.output then (
        process.output_eof <- true;
        Framing.finish process.decoder)
      else process.errors_eof <- true
  | count ->
      if descriptor = process.output then
        Framing.feed process.decoder (Bytes.sub_string bytes 0 count) |> List.iter (fun message ->
            if process.queued_bytes + String.length message > limits.max_bytes
               || Queue.length process.messages >= 1024 then
              raise (Error "worker exceeded the pending message limit");
            process.queued_bytes <- process.queued_bytes + String.length message;
            Queue.add message process.messages)
      else (
        let start = process.produced mod diagnostic_capacity in
        let before_wrap = min count (diagnostic_capacity - start) in
        Bytes.blit bytes 0 process.diagnostics start before_wrap;
        Bytes.blit bytes before_wrap process.diagnostics 0 (count - before_wrap);
        process.produced <- process.produced + count)
  | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK | Unix.EINTR), _, _) -> ()

let pump process cancelled deadline writing =
  check process cancelled deadline;
  let readers = (if process.output_eof then [] else [process.output]) @
                (if process.errors_eof then [] else [process.errors]) in
  let writers = if writing then [process.input] else [] in
  let timeout = Float.min 0.05 (Deadline.remaining deadline) in
  match Unix.select readers writers [] timeout with
  | readable, writable, _ ->
      List.iter (read process) readable;
      writable <> []
  | exception Unix.Unix_error (Unix.EINTR, _, _) -> false

(** Read diagnostic output the worker has already written, waiting at most
    [wait] seconds for more while the stream stays open. The number of reads
    is bounded, so a worker writing continuously cannot hold the host here. *)
let drain process wait =
  let limit = Deadline.after wait in
  let rec loop reads =
    if not process.errors_eof && reads > 0 then
      match Unix.select [process.errors] [] [] (Deadline.remaining limit) with
      | [], _, _ -> ()
      | _ -> read process process.errors; loop (reads - 1)
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> loop (reads - 1) in
  try loop (2 * diagnostic_capacity / 8192) with Unix.Unix_error _ -> ()

let excerpt_limit = 4096

let mark process = process.produced

(* Worker output is repaired to valid UTF-8, so that diagnostics and JSON
   can carry it. *)
let annotate ?(wait = 0.) process ~since message =
  if not process.closed then drain process wait;
  let truncated, text = retained process since in
  let length = String.length text in
  let truncated, text =
    if length > excerpt_limit then true, String.sub text (length - excerpt_limit) excerpt_limit
    else truncated, text in
  if text = "" then message
  else message ^ "\nworker output:\n" ^ (if truncated then "[earlier worker output omitted]\n" else "")
       ^ String.trim (Graded.Text.repair text)

let send ?(cancelled = fun () -> false) ~deadline process message =
  protect process (fun () ->
      check process cancelled deadline;
      (* The body is written as encoded, after its header, not copied into
         one frame. *)
      let body = Limits.encode limits message in
      List.iter (fun text ->
          let offset = ref 0 in
          while !offset < String.length text do
            if pump process cancelled deadline true then
              try
                let count = Unix.write_substring process.input text !offset (String.length text - !offset) in
                if count = 0 then raise (Error (annotate ~wait:0.5 process ~since:0
                    "worker closed its input before reading a message"));
                offset := !offset + count
              with
              | Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK | Unix.EINTR), _, _) -> ()
              | Unix.Unix_error (Unix.EPIPE, _, _) -> raise (Error (annotate ~wait:0.5 process ~since:0
                    "worker closed its input before reading a message"))
          done) [Framing.header body; body])

let receive ?(cancelled = fun () -> false) ~deadline process =
  protect process (fun () ->
      check process cancelled deadline;
      while Queue.is_empty process.messages do
        if process.output_eof then
          raise (Error (annotate ~wait:0.5 process ~since:0 "worker exited before returning a response"));
        ignore (pump process cancelled deadline false)
      done;
      let message = Queue.take process.messages in
      process.queued_bytes <- process.queued_bytes - String.length message;
      Limits.parse limits message)
