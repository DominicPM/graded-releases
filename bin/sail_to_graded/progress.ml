let enabled = ref false

let start = Unix.gettimeofday ()

let print phase =
  let heap = (Gc.quick_stat ()).Gc.heap_words in
  prerr_endline (Printf.sprintf "sail_to_graded: progress %.1fs heap_words=%d %s"
    (Unix.gettimeofday () -. start) heap phase)

(* Measuring live words with [Gc.stat] forces a full collection, which can
   dominate the elapsed time on a large model. *)
let report phase = if !enabled then print phase

let measure phase action =
  if not !enabled then action () else
  let started = Unix.gettimeofday () in
  Fun.protect action ~finally:(fun () ->
    let elapsed = Unix.gettimeofday () -. started in
    if elapsed >= 0.1 then
      print (Printf.sprintf "operation %.3fs %s" elapsed phase))
