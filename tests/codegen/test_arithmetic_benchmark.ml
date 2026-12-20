(** Exact natural, integer and rational loops written as generated code
    writes them, timed against the same loops over native [int].

    Each loop sums an array, pass after pass: its counter is a natural
    compared with the order test and advanced by the successor, its entries
    are read through the natural's slot, and its total is accumulated by the
    runtime's addition (and, for the integers, multiplication). The
    generated-style versions call the runtime exactly as a generated program
    does, through [Graded_rational] or its [Unlimited] operations, so that
    the measurement includes whatever the compiler does or does not inline
    across the library boundary. The client checks that every version
    computes the same total and prints the processor time per loop
    iteration of each and their ratio to native [int]. Timings vary with the
    machine's load, so nothing here fails on them: run it with
    [dune build @tests/arithmetic-benchmark] and read the ratios. *)

let size = 100_000 and rounds = 20

(* The best of a few runs, in processor time, and the result. *)
let timed f =
  let best = ref infinity and result = ref (f ()) in
  for _ = 1 to 3 do
    let start = Sys.time () in
    result := f ();
    best := Float.min !best (Sys.time () -. start)
  done;
  !result, !best

let report name native (value, seconds) (expected, native_seconds) =
  if value <> expected then failwith (Printf.sprintf "%s: total %d, expected %d" name value expected);
  let per seconds = seconds *. 1e9 /. float (size * rounds) in
  Printf.printf "%-34s %6.2f ns per iteration (ratio %5.1f to %s)\n" name (per seconds) (seconds /. native_seconds)
    native

(* Entries small enough that every total fits an [int], with both signs for
   the integers. *)
let entry index = index land 1023
let signed index = entry index - 512

let native_natural () =
  let values = Array.init size entry in
  let total = ref 0 in
  for _ = 1 to rounds do
    let rec loop i acc = if size <= i then acc else loop (i + 1) (acc + values.(i)) in
    total := loop 0 !total
  done;
  !total

let unlimited_natural () =
  let module U = Graded_rational.Unlimited in
  let values = Array.init size (fun index -> U.natural_of_small (entry index)) in
  let limit = U.natural_of_small size and total = ref (U.natural_of_small 0) in
  for _ = 1 to rounds do
    let rec loop i acc =
      if U.less_equal_natural limit i then acc
      else loop (U.successor_natural i) (U.add_natural acc values.(U.natural_slot i)) in
    total := loop (U.natural_of_small 0) !total
  done;
  U.natural_slot !total

let monitored_natural () =
  let open Graded_rational in
  let values = Array.init size (fun index -> natural_of_small (entry index)) in
  let limit = natural_of_small size and total = ref zero_natural in
  for _ = 1 to rounds do
    let rec loop i acc =
      if less_equal_natural limit i then acc
      else loop (successor_natural i) (add_natural acc values.(natural_slot i)) in
    total := loop zero_natural !total
  done;
  natural_slot !total

let native_integer () =
  let values = Array.init size signed in
  let total = ref 0 in
  for _ = 1 to rounds do
    let rec loop i acc =
      if size <= i then acc
      else let v = values.(i) in loop (i + 1) (if v <= 0 then acc + v * v else acc - v) in
    total := loop 0 !total
  done;
  !total

let monitored_integer () =
  let open Graded_rational in
  let module U = Unlimited in
  let values = Array.init size (fun index -> Z.of_int (signed index)) in
  let limit = U.natural_of_small size and total = ref zero_integer in
  for _ = 1 to rounds do
    let rec loop i acc =
      if U.less_equal_natural limit i then acc
      else
        let v = values.(U.natural_slot i) in
        loop (U.successor_natural i)
          (if less_equal_integer v zero_integer then add_integer acc (multiply_integer v v)
           else add_integer acc (negate_integer v)) in
    total := loop (U.natural_of_small 0) !total
  done;
  Z.to_int !total

(* Fractions with small denominators, whose sum stays small: the rational
   loop measures the runtime's normalised arithmetic against Zarith's. *)
let fraction index = Q.make (Z.of_int (signed index)) (Z.of_int (1 + (index land 7)))

let zarith_rational () =
  let values = Array.init size fraction in
  let total = ref Q.zero in
  for _ = 1 to rounds do
    let rec loop i acc = if size <= i then acc else loop (i + 1) (Q.add acc values.(i)) in
    total := loop 0 !total
  done;
  Z.to_int (Q.num (Q.mul !total (Q.of_int 840)))

let monitored_rational () =
  let open Graded_rational in
  let module U = Unlimited in
  let values = Array.init size (fun index ->
      let value = fraction index in Option.get (make (Q.num value) (U.natural_of_small (Z.to_int (Q.den value))))) in
  let limit = U.natural_of_small size and total = ref zero in
  for _ = 1 to rounds do
    let rec loop i acc =
      if U.less_equal_natural limit i then acc
      else loop (U.successor_natural i) (add acc values.(U.natural_slot i)) in
    total := loop (U.natural_of_small 0) !total
  done;
  Z.to_int (numerator (multiply !total (from_integer (Z.of_int 840))))

let () =
  let natural = timed native_natural in
  report "natural, Unlimited" "int" (timed unlimited_natural) natural;
  report "natural, monitored" "int" (timed monitored_natural) natural;
  let integer = timed native_integer in
  report "integer, monitored" "int" (timed monitored_integer) integer;
  let rational = timed zarith_rational in
  report "rational, monitored" "Zarith Q" (timed monitored_rational) rational
