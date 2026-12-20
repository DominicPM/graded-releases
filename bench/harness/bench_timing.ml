(** The time limits of a benchmark run. *)

type t = { timeout : float; processor : bool; kill_after : float option; backstop : float option }

let default ~timeout = {timeout; processor = false; kill_after = None; backstop = None}

let parse timing = function
  | "--timeout" :: value :: rest -> Some ({timing with timeout = float_of_string value}, rest)
  | "--processor-time" :: rest -> Some ({timing with processor = true}, rest)
  | "--kill-after" :: value :: rest -> Some ({timing with kill_after = Some (float_of_string value)}, rest)
  | "--wall-backstop" :: value :: rest -> Some ({timing with backstop = Some (float_of_string value)}, rest)
  | _ -> None

let usage = "[--timeout S] [--processor-time] [--kill-after S] [--wall-backstop S]"

let conflict timing = match timing with
  | {processor = true; kill_after = Some _; _} ->
      Some "--kill-after is the wall-clock kill of a wall-clock run; with --processor-time, \
             --wall-backstop sets the wall-clock safety net"
  | {processor = false; backstop = Some _; _} ->
      Some "--wall-backstop applies only with --processor-time; a wall-clock run is killed by --kill-after"
  | _ -> None

let timeout timing = timing.timeout

let clock timing = if timing.processor then Bench_pool.processor_seconds else Unix.gettimeofday

let limit ?(audit = 0.) timing =
  if timing.processor then
    Bench_pool.Processor {stop = 2. *. timing.timeout +. 10. +. audit;
                          backstop = Option.value timing.backstop
                              ~default:(Float.max 3600. (100. *. timing.timeout +. audit))}
  else Bench_pool.Wall (Option.value timing.kill_after ~default:(3. *. timing.timeout +. 30. +. audit))
