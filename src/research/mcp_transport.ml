[@@@warning "+4"]

(** The byte transport beneath MCP: lines in, lines out; see the interface. *)

let max_bytes = Graded_wire.Limits.agent.max_bytes

(* Every connection's output queue is charged to one allowance for the
   process, so that sixteen clients that have stopped reading cannot together
   hold sixteen times the per-connection limit. A connection whose message
   would pass it is shut down like one that passes its own. *)
let process_output_limit = 16 * max_bytes
let process_limit = Atomic.make process_output_limit
let queued_output = Atomic.make 0

(* What a closed input's client still reads of the output queued for it. *)
let drain_seconds = 10.

let queued_output_bytes () = Atomic.get queued_output

let with_process_output_limit limit action =
  let previous = Atomic.exchange process_limit limit in
  Fun.protect ~finally:(fun () -> Atomic.set process_limit previous) action

type line = Line of string | Oversized

let never_stopped () = false

(* The line reader shared by both transports. [wait] blocks briefly until the
   descriptor may be readable; [stopping] drops undelivered input. *)
let read_lines_using ~stopping ~wait channel deliver =
  let buffer = Buffer.create 4096 and chunk = Bytes.create 8192 in
  let oversized = ref false in
  let clear () = if Buffer.length buffer > 65536 then Buffer.reset buffer else Buffer.clear buffer in
  let consume () =
    if stopping () then (oversized := false; clear ())
    else if !oversized then (oversized := false; clear (); deliver Oversized)
    else (let line = Buffer.contents buffer in clear (); deliver (Line line)) in
  let append start length =
    if not (stopping ()) && not !oversized then
      if length > max_bytes - Buffer.length buffer then (clear (); oversized := true)
      else Buffer.add_subbytes buffer chunk start length in
  let rec read () = if not (stopping ()) then (
    let count = try input channel chunk 0 (Bytes.length chunk) with
      | Sys_blocked_io -> wait (); -1
      | Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK), _, _) -> wait (); -1
      | Unix.Unix_error (Unix.EINTR, _, _) -> -1 in
    if count < 0 then read ()
    else if count = 0 then (if Buffer.length buffer > 0 || !oversized then consume ())
    else (
      let start = ref 0 in
      for index = 0 to count - 1 do
        if Bytes.get chunk index = '\n' then (
          append !start (index - !start); consume (); start := index + 1)
      done;
      append !start (count - !start);
      read ())) in
  read ()

let read_lines ?stopped channel deliver =
  let descriptor = Unix.descr_of_in_channel channel in
  (* Try the channel before waiting on its descriptor: input may already be
     buffered even when the underlying descriptor is not readable. *)
  let stopping = match stopped with
    | None -> never_stopped
    | Some stopped -> Unix.set_nonblock descriptor; stopped in
  let readable = [descriptor] in
  let wait () =
    try ignore (Unix.select readable [] [] 0.05)
    with Unix.Unix_error (Unix.EINTR, _, _) -> () in
  read_lines_using ~stopping ~wait channel deliver

let write_before deadline descriptor text =
  let rec loop offset =
    if offset < String.length text then (
      if Deadline.expired deadline then raise (Unix.Unix_error (Unix.ETIMEDOUT, "protocol write", ""));
      try
        let _, writable, _ = Unix.select [] [descriptor] [] (min 0.05 (Deadline.remaining deadline)) in
        if writable = [] then loop offset
        else match Unix.write_substring descriptor text offset (String.length text - offset) with
          | 0 -> raise (Unix.Unix_error (Unix.EPIPE, "protocol write", ""))
          | count -> loop (offset + count)
      with Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK | Unix.EINTR), _, _) -> loop offset) in
  loop 0

let write_all ?(seconds = 10.) descriptor text =
  if Float.is_nan seconds || seconds <= 0. then invalid_arg "writer deadline must be positive";
  Unix.set_nonblock descriptor;
  write_before (Deadline.after seconds) descriptor text

(* A served connection's output. Call workers are shared by every connection
   of the process, so none may wait for one client to read: a message is
   queued and written as far as the descriptor accepts it at once, and the
   connection's own reading domain writes the rest as the client drains it.
   A client that has left more than [output_limit] bytes unread has stopped
   reading altogether, and its connection is shut down; a slow one only
   waits for its own replies. *)
let output_limit = 4 * max_bytes

module Output = struct
  type t = { descriptor : Unix.file_descr; lock : Mutex.t; lines : string Queue.t;
             mutable offset : int; mutable bytes : int; mutable failure : string option }

  let create descriptor =
    Unix.set_nonblock descriptor;
    {descriptor; lock = Mutex.create (); lines = Queue.create (); offset = 0; bytes = 0; failure = None}

  (* Whatever the queue still holds is discarded and uncharged. *)
  let discard_locked output =
    ignore (Atomic.fetch_and_add queued_output (- output.bytes));
    Queue.clear output.lines;
    output.offset <- 0;
    output.bytes <- 0

  let fail_locked output reason =
    if Option.is_none output.failure then (
      output.failure <- Some reason;
      discard_locked output;
      (try Unix.shutdown output.descriptor Unix.SHUTDOWN_ALL with Unix.Unix_error _ -> ()))

  (* Write what the descriptor accepts now, never waiting. *)
  let rec flush_locked output =
    match Queue.peek_opt output.lines with
    | None -> ()
    | Some line ->
        match Unix.write_substring output.descriptor line output.offset (String.length line - output.offset) with
        | 0 -> fail_locked output "the client closed the connection"
        | count ->
            output.bytes <- output.bytes - count;
            ignore (Atomic.fetch_and_add queued_output (- count));
            if output.offset + count = String.length line then (ignore (Queue.pop output.lines); output.offset <- 0)
            else output.offset <- output.offset + count;
            flush_locked output
        | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK), _, _) -> ()
        | exception Unix.Unix_error (Unix.EINTR, _, _) -> flush_locked output
        | exception Unix.Unix_error (error, _, _) -> fail_locked output (Unix.error_message error)

  let check_locked output = match output.failure with
    | Some reason -> raise (Sys_error ("the protocol output is closed: " ^ reason))
    | None -> ()

  let send output text = Mutex.protect output.lock (fun () ->
      check_locked output;
      let size = String.length text + 1 in
      if size > output_limit - output.bytes then
        fail_locked output (Printf.sprintf "the client left %d bytes of protocol output unread" output.bytes)
      else if Atomic.fetch_and_add queued_output size + size > Atomic.get process_limit then (
        ignore (Atomic.fetch_and_add queued_output (- size));
        fail_locked output (Printf.sprintf "the server's protocol output queued for all its clients reached %d bytes"
                              (Atomic.get process_limit)))
      else (
        Queue.push text output.lines;
        Queue.push "\n" output.lines;
        output.bytes <- output.bytes + size;
        flush_locked output);
      check_locked output)

  (* The connection has ended: what it never wrote is no longer held. *)
  let close output = Mutex.protect output.lock (fun () -> discard_locked output)

  let pending output = Mutex.protect output.lock (fun () -> output.bytes > 0 && Option.is_none output.failure)
  let flush output = Mutex.protect output.lock (fun () -> flush_locked output)

  let wait output timeout =
    try ignore (Unix.select [] [output.descriptor] [] timeout) with Unix.Unix_error (Unix.EINTR, _, _) -> ()

  let drain output deadline =
    while pending output && not (Deadline.expired deadline) do
      wait output (min 0.05 (Deadline.remaining deadline));
      flush output
    done
end

(* A line writer for a bridge, which must never wait for its client: the
   thread that relays an authority's answers also drains the authority's
   socket, so one client slow to read would otherwise stall every answer of
   the session, and the authority, whose own queue for the bridge is bounded,
   would drop it. Lines are queued, written as far as the descriptor takes
   them at once, and the rest by a domain of the writer's own as the client
   drains it. A client that leaves more than {!Output}'s limit unread fails
   the writer, so that its session ends visibly. *)
type spill = { send : string -> unit; queue : Output.t; wake : Mutex.t; woken : Condition.t; stop : bool Atomic.t;
               flusher : unit Domain.t }

let spilling output =
  let queue = Output.create (Unix.descr_of_out_channel output) in
  let wake = Mutex.create () and woken = Condition.create () and stop = Atomic.make false in
  let flusher = Graded.Domain_budget.spawn (fun () ->
      while not (Atomic.get stop) do
        if Output.pending queue then (Output.wait queue 0.05; Output.flush queue)
        else Mutex.protect wake (fun () ->
            if not (Output.pending queue) && not (Atomic.get stop) then Condition.wait woken wake)
      done) in
  let send text =
    Output.send queue text;
    Mutex.protect wake (fun () -> Condition.signal woken) in
  {send; queue; wake; woken; stop; flusher}

let spill_send spill text = spill.send text

let spill_close spill ~seconds =
  Output.drain spill.queue (Deadline.after seconds);
  Atomic.set spill.stop true;
  Mutex.protect spill.wake (fun () -> Condition.signal spill.woken);
  Domain.join spill.flusher;
  Output.close spill.queue
