(** Forked benchmark workers reporting one JSON value each over a pipe. *)
module Json = Graded_wire.Json

type 'a child = {
  input : 'a;
  pid : int;
  output : Unix.file_descr;
  started : float;
  buffer : Buffer.t;
}

external core_usage_values : unit -> float array = "graded_bench_core_usage"

let number value = Json.Number (Printf.sprintf "%.6g" value)

let core_usage () = match core_usage_values () with
  | [| processor; performance; instructions; cycles |] ->
      ["core_usage", Json.Object [
          "processor_seconds", number processor;
          "performance_seconds", number performance;
          "performance_share", number (if processor > 0. then performance /. processor else 0.);
          "instructions", Json.integer (Float.to_int instructions);
          "cycles", Json.integer (Float.to_int cycles)]]
  | _ -> []

(* Arm a one-shot timer on this process's processor time, or disarm it with
   0. Its signal, SIGPROF, terminates the process: nothing here handles it. *)
let profile_timer limit =
  ignore (Unix.setitimer Unix.ITIMER_PROF {Unix.it_interval = 0.; it_value = limit})

type limit = Wall of float | Processor of { stop : float; backstop : float }

let spawn ?processor_limit task input =
  let reading, writing = Unix.pipe ~cloexec:true () in
  match Unix.fork () with
  | 0 ->
      Unix.close reading;
      Option.iter profile_timer processor_limit;
      let result = try task input with exception_ ->
        Json.Object ["answer", Json.String "error";
                     "error", Json.String (Printexc.to_string exception_)] in
      if Option.is_some processor_limit then profile_timer 0.;
      let result = match result with
        | Json.Object fields -> Json.Object (fields @ core_usage ())
        | result -> result in
      let text = Json.encode result in
      let bytes = Bytes.unsafe_of_string text in
      let rec write offset =
        if offset < Bytes.length bytes then
          write (offset + Unix.write writing bytes offset (Bytes.length bytes - offset)) in
      write 0;
      Unix._exit 0
  | pid ->
      Unix.close writing;
      {input; pid; output = reading; started = Unix.gettimeofday (); buffer = Buffer.create 4096}

let processor_seconds () =
  let times = Unix.times () in
  times.tms_utime +. times.tms_stime

let status_text = function
  | Unix.WEXITED code -> Printf.sprintf "exit %d" code
  | Unix.WSIGNALED signal -> Printf.sprintf "signal %d" signal
  | Unix.WSTOPPED signal -> Printf.sprintf "stopped %d" signal

(* The children's processor time this process has collected. Reaping a
   child adds its time, so the difference across one [waitpid] is that
   child's own. *)
let children_seconds () =
  let times = Unix.times () in
  times.tms_cutime +. times.tms_cstime

let finish child ~killed =
  Unix.close child.output;
  let before = children_seconds () in
  let _, status = Unix.waitpid [] child.pid in
  match killed with
  | Some (Wall _) -> Json.Object ["answer", Json.String "killed"; "limit", Json.String "wall"]
  | Some (Processor _) ->
      Json.Object ["answer", Json.String "killed"; "limit", Json.String "wall-backstop";
                   "processor_seconds", number (children_seconds () -. before)]
  | None -> match Json.parse (Buffer.contents child.buffer), status with
    | result, _ -> result
    | exception _ when status = Unix.WSIGNALED Sys.sigprof ->
        Json.Object ["answer", Json.String "killed"; "limit", Json.String "processor"]
    | exception _ -> Json.Object ["answer", Json.String "crashed";
                                  "status", Json.String (status_text status)]

let run ~jobs ~limit ~task ~on_result inputs =
  if jobs < 1 then invalid_arg "Bench_pool.run: jobs must be positive";
  let processor_limit, kill_after = match limit with
    | Wall seconds -> None, seconds
    | Processor {stop; backstop} -> Some stop, backstop in
  let pending = ref inputs and running = ref [] in
  let chunk = Bytes.create 65536 in
  let rec loop () =
    while List.length !running < jobs && !pending <> [] do
      match !pending with
      | input :: rest ->
          pending := rest; running := spawn ?processor_limit task input :: !running
      | [] -> ()
    done;
    if !running <> [] then begin
      let now = Unix.gettimeofday () in
      let expired, live = List.partition (fun child -> now -. child.started > kill_after) !running in
      List.iter (fun child ->
          Unix.kill child.pid Sys.sigkill;
          on_result child.input (finish child ~killed:(Some limit))) expired;
      running := live;
      let ready, _, _ = try Unix.select (List.map (fun child -> child.output) live) [] [] 0.5
        with Unix.Unix_error (Unix.EINTR, _, _) -> [], [], [] in
      List.iter (fun descriptor ->
          let child = List.find (fun child -> child.output = descriptor) !running in
          match Unix.read descriptor chunk 0 (Bytes.length chunk) with
          | 0 ->
              running := List.filter (fun other -> other.pid <> child.pid) !running;
              on_result child.input (finish child ~killed:None)
          | count -> Buffer.add_subbytes child.buffer chunk 0 count) ready;
      loop ()
    end in
  loop ()
